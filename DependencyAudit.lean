import Lean

/- Run with lake env lean --run DependencyAudit.lean in a built checkout.
Load the kernel data without loading extensions. This check is separate
from the standard #print axioms and collectAxioms reports in Audit.lean. -/

open Lean

namespace DependencyAudit

abbrev Decls := Std.HashMap Name ConstantInfo

def allowed := #[`propext, `Classical.choice, `Quot.sound]

def fail {α : Type} (s : String) : IO α := throw <| IO.userError s

def lookup (env : Kernel.Environment) (n : Name) : IO ConstantInfo := do
  let some ci := env.find? n | fail s!"Missing declaration {n}"
  unless ci.name == n do fail s!"Name mismatch on {n}"
  return ci

/-- Compare against a separate, clean import of Lean's Init. -/
def verifyFoundations (k : Kernel.Environment) : IO Unit := do
  let init ← importModules #[{module := `Init}] {} (trustLevel := 0) (loadExts := false)
  for n in allowed do
    let .axiomInfo original ← lookup init.toKernelEnv n | fail s!"Missing Init axiom {n}"
    let .axiomInfo used ← lookup k n | fail s!"Expected axiom {n}"
    unless original.levelParams == used.levelParams && original.type == used.type &&
        !used.isUnsafe do fail s!"Axiom type or universe parameters differ for {n}"
    IO.println s!"Init declaration matches {n}"

/-- Inspect types and values, including theorem proofs and opaque bodies.
Bring in all mutual inductive types and constructors for replay. -/
def scan (k : Kernel.Environment) (roots : Array Name) (includeCode : Bool := false) : IO Decls := do
  let mut found : Decls := {}
  let mut todo := roots.toList
  repeat
    let n :: rest := todo | break
    todo := rest
    if found.contains n then continue
    let ci ← lookup k n
    found := found.insert n ci
    if let .axiomInfo _ := ci then
      unless allowed.contains n do fail s!"Unapproved axiom {n}"
    if !includeCode && (ci.isUnsafe || ci.isPartial) then fail s!"Skipped by replay: {n}"
    for dep in ci.type.getUsedConstants do
      unless found.contains dep do todo := dep :: todo
    if let some value := ci.value? (allowOpaque := true) then
      for dep in value.getUsedConstants do
        unless found.contains dep do todo := dep :: todo
    match ci with
    | .inductInfo v =>
      for dep in v.all ++ v.ctors do
        unless found.contains dep do todo := dep :: todo
    | .ctorInfo v =>
      unless found.contains v.induct do todo := v.induct :: todo
    | .recInfo v =>
      for dep in v.all do
        unless found.contains dep do todo := dep :: todo
      for r in v.rules do
        for dep in r.rhs.getUsedConstants do
          unless found.contains dep do todo := dep :: todo
    | _ => pure ()
  return found

def summarize (label : String) (ds : Decls) : IO Unit := do
  let mut axs : Array Name := #[]
  let mut thms := 0
  let mut defs := 0
  for (n,ci) in ds do
    match ci with
    | .axiomInfo _ => axs := axs.push n
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ => defs := defs + 1
    | _ => pure ()
  IO.println s!"{label}: {ds.size} reachable constants, {thms} theorems, {defs} definitions"
  IO.println s!"  Axioms: {axs.qsort Name.lt}"
  unless axs.size == 3 && allowed.all (fun n => axs.contains n) do
    fail s!"Unexpected axiom set for {label}"

/-- Replay the selected declarations with no preloaded libraries at all.
Confirm every declaration is present after replay and even the proof bodies
match those that were scanned. -/
def replayChecked (ds : Decls) : IO Unit := do
  let initial ← mkEmptyEnvironment 0
  unless initial.toKernelEnv.constants.fold (fun _ _ _ => false) true do fail "Nonempty initial kernel"
  IO.println "Replaying in an empty kernel, trust level 0"
  (← IO.getStdout).flush
  let out ← initial.replay ds
  let k := out.toKernelEnv
  let replayAxioms := k.constants.fold (fun axs _ ci => match ci with
    | .axiomInfo v => axs.push v.name
    | _ => axs) (#[] : Array Name)
  unless replayAxioms.size == allowed.size && allowed.all (fun n => replayAxioms.contains n) do
    fail s!"Unexpected axioms after replay {replayAxioms}"
  IO.println s!"All axioms in the resulting kernel: {replayAxioms.qsort Name.lt}"
  let mut checked := 0
  for (n,ci) in ds do
    let verified ← lookup k n
    unless ci.type == verified.type && ci.levelParams == verified.levelParams &&
        ci.value? (allowOpaque := true) == verified.value? (allowOpaque := true) do
      fail s!"Different type or body after replay at {n}"
    checked := checked + 1
  IO.println s!"Replay verified every one of {checked} declarations."

/-- Confirm that manuscript targets are theorems and each stated supporting
result occurs in the proof, following only project declarations. No attempt
is made here to interpret mathematical prose. -/
def verifyManuscripts (k : Kernel.Environment) (project : Array Name)
    (focused := false) : IO (Array Name) := do
  let mut targets := #[]
  let mut declared : Std.HashSet Name := {}
  for n in project do declared := declared.insert n
  let full := fun (s : String) =>
    if s.startsWith "A57." then s.toName else ("SpectralMixing." ++ s).toName
  for (file,pages) in #[("Questions.tex",11),("Structure.tex",32),("Construction.tex",12),("A57.tex",6),
                         ("Boundary.tex",8),("examples/Symmetry.tex",3),("examples/Quartic.tex",7),
                         ("examples/Witness.tex",2),("examples/Hadamard.tex",8),
                         ("examples/Repeated.tex",7),("examples/Hankel.tex",4),
                         ("examples/Gap.tex",3),("examples/Joint.tex",8),
                         ("examples/Many.tex",9),
                         ("examples/Sizes.tex",6),
                         ("examples/jepa-Parity.tex",4),
                         ("examples/jepa-Peak.tex",4),
                         ("examples/jepa-Triple.tex",7),
                         ("examples/jepa-Spin.tex",15),
                         ("examples/jepa-Parts.tex",4),
                         ("examples/jepa-Lift.tex",5),
                         ("examples/jepa-Powers.tex",4),
                         ("examples/jepa-Twelve.tex",4),
                         ("examples/jepa-Twenty.tex",2),
                         ("examples/jepa-Sixteen.tex",5)] do
    if focused && file != "Questions.tex" then continue
    let source ← IO.FS.readFile file
    let paper ← if file == "Boundary.tex" then do
        let [core,_] := source.splitOn "% end formal core" | fail "Missing end of formal core"
        pure core
      else pure source
    let parts := paper.splitOn "\\newpage"
    unless parts.length == pages do fail s!"Page count changed in {file}"
    let mut count := 0
    let mut links := 0
    for part in parts, page in [1:pages+1] do
      let mut rows := 0
      for line in part.splitOn "\n" do
        let extra := line.startsWith "% supplement "
        unless line.startsWith "% proof " || (extra && !focused) do continue
        let name::rest := (line.splitOn " ").drop 2 | fail s!"Missing theorem in {file}"
        let n := full name
        targets := targets.push n
        let .thmInfo _ ← lookup k n | fail s!"Expected a theorem: {n}"
        unless declared.contains n do fail s!"Unlisted project theorem: {n}"
        let mut visited : Std.HashSet Name := {}
        let mut todo := [n]
        repeat
          let a::xs := todo | break
          todo := xs
          if visited.contains a then continue
          visited := visited.insert a
          let ci ← lookup k a
          if let some val := ci.value? (allowOpaque := true) then
            for d in val.getUsedConstants do
              if declared.contains d && !visited.contains d then todo := d :: todo
        for dep in rest do
          let d := full dep
          let .thmInfo _ ← lookup k d | fail s!"Expected supporting theorem: {d}"
          if d == n || !visited.contains d then fail s!"{file} p. {page}: missing proof link {n} -> {d}"
          links := links + 1
        rows := rows + 1
        count := count + 1
      if rows == 0 then fail s!"Missing proof map on {file} p. {page}"
    IO.println s!"{file}: checked {count} theorem references and {links} proof links on {pages} pages."
  return targets

def previous : Array Name := #[`A57.Reduction.coefficient, `A57.Order.coefficient_test,
      `A57.Order.scalarList, `A57.Compute.listAll, `A57.Compute.work,
      `A57.Compute.work_bound, `A57.Search.Strong.rigid_block, `A57.Search.four_blocks]

/-- Independent imports can make Lean generate the same equation or
congruence lemma in multiple modules. Compare every copy with the kernel
declaration, including the proof. Count the identical theorem only once. -/
def project (env : Environment) : IO (Array ConstantInfo × Nat) := do
  let helpers := #[`SpectralMixing.averageMixing.eq_1,
    `SpectralMixing.averageMixing.congr_simp, `SpectralMixing.timeAverage.congr_simp,
    `A57.Witness.Flat.walsh.eq_1]
  let mut decls := #[]
  let mut seen : Std.HashSet Name := {}
  let mut files := 0
  for m in env.header.modules, md in env.header.moduleData do
    unless (`A57).isPrefixOf m.module || (`math).isPrefixOf m.module ||
        (`Witness).isPrefixOf m.module do continue
    files := files + 1
    unless md.constNames.size == md.constants.size do fail s!"Module size mismatch {m.module}"
    for n in md.constNames, ci in md.constants do
      unless n == ci.name do fail s!"Module name mismatch at {n}"
      if helpers.contains n then
        let .thmInfo localCopy := ci | fail s!"Expected generated theorem at {n}"
        let .thmInfo original ← lookup env.toKernelEnv n | fail s!"Missing kernel theorem at {n}"
        unless localCopy.levelParams == original.levelParams &&
            localCopy.type.equal original.type && localCopy.value.equal original.value do
          fail s!"Different generated theorem in {m.module} at {n}"
        if seen.contains n then
          IO.println s!"Identical generated proof in {m.module}: {n}"
          continue
      if seen.contains n then fail s!"Duplicate declaration {n}"
      seen := seen.insert n
      decls := decls.push ci
  return (decls, files)

/-- Replay the public results of the short entry point and the stronger
construction statements they cite, including the five-mask certificate. -/
def questions : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `A57.Questions}] {} (trustLevel := 0) (loadExts := false)
  let k := env.toKernelEnv
  IO.println s!"Lean {Lean.versionString}"
  verifyFoundations k
  let targets := #[`A57.Questions.four_and_four, `A57.Questions.beyond_cycle,
    `A57.Questions.count_test, `A57.Questions.binary, `A57.Questions.triple,
    `A57.Questions.from_table, `A57.Questions.quintuple, `A57.five_orders,
    `A57.Questions.eventual, `A57.Questions.orders, `A57.Witness.all_orders,
    `A57.powers_of_two, `A57.three_orders, `A57.which_orders, `A57.four_state_witness]
  for n in targets do
    let .thmInfo _ ← lookup k n | fail s!"Expected a theorem at {n}"
    IO.println s!"Checking {n}"
  let (decls, files) ← project env
  let imported := decls.map (·.name)
  IO.println s!"Imported {files} project modules for the four questions."
  let cited ← verifyManuscripts k imported true
  let ds ← scan k (targets ++ cited)
  for n in #[`A57.Witness.Example.verified, `A57.Witness.Example.degrees,
      `A57.Witness.Masks.Valid.states, `A57.layer_size, `A57.walk_property, `A57.continuous_time_limit,
      `A57.Witness.Double.Design.double_roots, `A57.TwoLayer.Board.realization,
      `A57.TwoLayer.Seed.injective, `A57.TwoLayer.degree_of_block,
      `A57.Twenty.direct4, `A57.Twenty.direct5, `A57.Twenty.seed5, `A57.Twelve.rising_inj,
      `A57.TwoLayer.Seed.fold_injective, `A57.TwoLayer.Seed.series] do
    unless ds.contains n do fail s!"Missing dependency at {n}"
  for n in previous ++ #[`A57.Boundary.criterion, `A57.Hankel.criterion] do
    if imported.contains n then fail s!"Unexpected import of {n}"
    if ds.contains n then fail s!"Unexpected dependency at {n}"
  IO.println "The focused build omits the old occurrence test and the marked-vertex criteria."
  let mut used := 0
  let mut modules := 0
  for m in env.header.modules, md in env.header.moduleData do
    unless (`A57).isPrefixOf m.module || (`math).isPrefixOf m.module ||
        (`Witness).isPrefixOf m.module do continue
    let here := md.constNames.filter fun n => ds.contains n
    used := used + here.size
    if !here.isEmpty then modules := modules + 1
  IO.println s!"Used {used} project declarations in {modules} project modules."
  summarize "Four questions, including dependencies" ds
  replayChecked ds
  IO.println "A57 short proof replay passed."

def audit : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `Witness
  let env ← importModules #[{module := root}] {} (trustLevel := 0) (loadExts := false)
  let k := env.toKernelEnv
  IO.println s!"Lean {Lean.versionString}"
  verifyFoundations k
  let mut roots := #[]
  let mut modes : Array Name := #[]
  let mut safe : Array Name := #[]
  let mut thmRoots : Array Name := #[]
  let (decls, modules) ← project env
  let mut theorems := 0
  for ci in decls do
    let n := ci.name
    if let .axiomInfo _ := ci then fail s!"Project axiom {n}"
    if let .thmInfo _ := ci then
      theorems := theorems + 1
      thmRoots := thmRoots.push n
    if ci.isUnsafe then fail s!"Unexpected unsafe declaration {n}"
    if ci.isPartial then
      unless n == Compiler.mkUnsafeRecName n.getPrefix do fail s!"Unrecognized partial code {n}"
      let .defnInfo defn ← lookup k n.getPrefix | fail s!"Missing safe definition for {n}"
      unless defn.safety == .safe && defn.type == ci.type do fail s!"Non-safe companion for {n}"
      modes := modes.push n
    else safe := safe.push n
    roots := roots.push n
  IO.println s!"Project: {modules} modules, {roots.size} declarations, {theorems} theorems"
  if roots.isEmpty || thmRoots.isEmpty then fail "Missing project declarations"
  unless roots.toList.eraseDups.length == roots.size do fail "Duplicate declaration names"
  unless modules == 582 do fail "Unexpected project module count"
  let _ ← verifyManuscripts k roots
  (← IO.getStdout).flush
  let endpoints := #[`A57.classification, `A57.pencil_classification, `A57.unlabelled_classification, `A57.primitive_time_rank,
    `A57.exact_classification, `A57.exact_outputs, `A57.enumeration_walk, `A57.primitive_walk]
  for n in endpoints do
    let .thmInfo _ ← lookup k n | fail s!"Expected a theorem at {n}"
    let ds ← scan k #[n]
    summarize (toString n) ds
    let required := if n == `A57.primitive_time_rank || n == `A57.primitive_walk then
      #[`SpectralMixing.Intersections.alternates,
        `SpectralMixing.Intersections.commutes, `SpectralMixing.Intersections.diagonal_lap,
        `SpectralMixing.order_two, `SpectralMixing.no_alternation,
        `A57.primitive_rank]
      else
        #[`SpectralMixing.Layers.Code.generates, `SpectralMixing.Layers.integer_span,
          `SpectralMixing.Layers.Full.frame, `SpectralMixing.Modes.exists_split,
          `SpectralMixing.Layers.Table.Valid.rules_spec, `SpectralMixing.Layers.local_iff,
          `SpectralMixing.Layers.Table.Valid.reachable_iff]
    for name in required ++ #[`SpectralMixing.timeAverage_eq,
        `SpectralMixing.Modes.mean_probability] do
      unless ds.contains name do fail s!"Missing dependency of {n} on {name}"
    if n == `A57.unlabelled_classification then
      for name in #[`SpectralMixing.Layers.Code.equivalent_iff,
          `SpectralMixing.Layers.Table.Valid.recover] do
        unless ds.contains name do fail s!"Missing dependency of {n} on {name}"
    if n == `A57.primitive_walk || n == `A57.enumeration_walk then
      let direct := if n == `A57.primitive_walk then
        #[`A57.counted_intersections, `A57.primitive_time_rank] else #[`A57.exact_outputs]
      for name in direct ++ #[`A57.walk_rank_iff, `A57.continuous_time_limit] do
        unless ds.contains name do fail s!"Missing walk dependency in {n} at {name}"
    if n == `A57.exact_classification || n == `A57.exact_outputs || n == `A57.enumeration_walk then
      for name in #[`SpectralMixing.Layers.Exact.enumerate,
          `SpectralMixing.Layers.Exact.Recipe.run, `SpectralMixing.Layers.Exact.Recipe.encode,
          `SpectralMixing.Layers.Exact.Recipe.ready_iff,
          `SpectralMixing.Layers.Exact.Recipe.test_iff, `SpectralMixing.Layers.Exact.gramDet_iff,
          `SpectralMixing.Layers.Exact.Recipe.complete_eq,
          `SpectralMixing.Layers.Exact.Recipe.outputs] do
        unless ds.contains name do fail s!"Missing rational calculation in {n} at {name}"
    if n == `A57.pencil_classification then
      for name in #[`SpectralMixing.Layers.separated_iff,
          `SpectralMixing.Layers.Table.Valid.pencil_iff] do
        unless ds.contains name do fail s!"Missing dependency of {n} on {name}"
    (← IO.getStdout).flush
  -- The graph and the target must play no part in selecting or identifying codes.
  let inputs := #[`SpectralMixing.Layers.Code, `SpectralMixing.Layers.Code.Carries,
    `SpectralMixing.Layers.Table.Valid, `SpectralMixing.Layers.Table.Covers,
    `SpectralMixing.Layers.Table.Valid.rules, `SpectralMixing.Layers.Table.Rules.Accept,
    `SpectralMixing.Layers.Table.Valid.complete, `SpectralMixing.Layers.Table.Valid.pencil]
  let selection ← scan k inputs
  let forbidden := #[`SimpleGraph, `SpectralMixing.averageMixing, `SpectralMixing.Modes.mixing,
    `SpectralMixing.timeAverage, `SpectralMixing.RankTwoTest,
    `SpectralMixing.Layers.Code.graph, `SpectralMixing.Layers.Table.Valid.outputs]
  for n in forbidden do
    if selection.contains n then fail s!"Unexpected input dependency on {n}"
  IO.println "Code parameters, rules and transport have no graph or average-mixing dependency."
  let pencil ← scan k #[`SpectralMixing.Layers.Table.Valid.pencil,
    `SpectralMixing.Layers.Table.Valid.complete, `SpectralMixing.Layers.Table.Covers]
  for n in #[`SpectralMixing.Layers.Full.frame, `SpectralMixing.Modes,
      `SpectralMixing.Layers.Table.Valid.rules] do
    if pencil.contains n then fail s!"Unexpected pencil dependency on {n}"
  IO.println "The pencil uses no modes, common frame or compressed rules."
  let exactEnumeration ← scan k #[`SpectralMixing.Layers.Exact.enumerate]
  for n in forbidden ++ #[`Real, `SpectralMixing.Modes,
      `SpectralMixing.Layers.Table, `SpectralMixing.Layers.Code] do
    if exactEnumeration.contains n then fail s!"Unexpected finite enumeration dependency on {n}"
  for n in #[`SpectralMixing.Layers.Exact.Recipe.run, `SpectralMixing.Layers.Exact.Recipe.Ready,
      `SpectralMixing.Layers.Exact.Recipe.WordTest,
      `SpectralMixing.Layers.Exact.Recipe.scores, `SpectralMixing.Layers.Exact.gramDet] do
    unless exactEnumeration.contains n do fail s!"Missing finite enumeration dependency on {n}"
  IO.println "The finite enumeration uses rational arithmetic with no Real, graph, abstract table or mixing target."
  IO.println s!"Generated recursion helpers outside replay: {modes.size}"

  let structureInputs := #[`A57.Order.scalarList, `A57.Order.Seed.Screen, `A57.Order.Seed.Makes,
      `A57.Order.Seed.diagrams, `A57.Order.Seed.roots, `A57.Order.Seed.scale, `A57.Order.Seed.factor,
      `A57.Order.Seed.signed, `A57.Order.Seed.slot, `A57.Order.Seed.load, `A57.Order.Pool, `A57.Order.Pool.Closed, `A57.Order.Pool.SelfDual,
      `A57.Order.Pool.Oriented, `A57.Order.Diagram, `A57.Order.bases, `A57.Order.emit,
      `A57.Order.Packet, `A57.Order.OneBlock, `A57.Order.InBlocks,
      `A57.Order.Packet.Equivalent, `A57.Order.RootCode.obstruction,
      `A57.Order.RootCode.selected, `A57.Order.RootCode.Generates, `A57.Order.RootCode.K]
  let selection2 ← scan k structureInputs
  for name in forbidden ++ #[`SpectralMixing.Modes, `SpectralMixing.Layers.Table,
      `SpectralMixing.Layers.Code, `SpectralMixing.Layers.Exact.enumerate,
      `A57.Order.draw, `A57.Order.Packet.graph, `SpectralMixing.Pattern] do
    if selection2.contains name then fail s!"Unexpected structural input dependency on {name}"
  IO.println "The structural data, tests, output matrices and comparison use no graph, mixing, modes, old integer tables or signed patterns."
  let initialData ← scan k #[`A57.Order.Seed.choices, `A57.Order.Seed.pools,
      `A57.Order.Seed.roots, `A57.Order.Seed.scale, `A57.Order.Seed.load]
  for n in #[`A57.Order.Diagram, `A57.Order.RootCode, `A57.Order.bases, `A57.Order.geometry,
      `A57.Order.RootCode.obstruction, `A57.Order.Pool.SelfDual] do
    if initialData.contains n then fail s!"Unexpected scalar dependency on {n}"
  let scalarConstruction ← scan k #[`A57.Order.scalarList]
  for n in #[`A57.Order.bases, `A57.Order.RootCode.catalogue, `A57.Order.Diagram.catalogue,
      `A57.Order.Pool.candidates, `A57.Order.Diagram.parameters, `A57.Compute.records] do
    if scalarConstruction.contains n then fail s!"Unexpected scalar list dependency on {n}"
  for n in #[`A57.Order.Seed.choices, `A57.Order.Seed.Screen, `A57.Order.Seed.load,
      `A57.Order.Seed.factor, `A57.Order.Seed.Makes, `A57.Order.Seed.roots, `A57.Order.Seed.scale,
      `A57.Order.Pool.SelfDual, `A57.Order.RootCode.obstruction, `A57.Reduction.coefficient] do
    unless scalarConstruction.contains n do fail s!"Missing scalar list input {n}"
  IO.println "The scalar screen and pool formulas precede any subgroup choice. The scalar list does not call the earlier pool search."
  let computation ← scan k #[`A57.Compute.listAll, `A57.Compute.work]
  for name in forbidden ++ #[`Real, `SpectralMixing.Modes, `SpectralMixing.Layers.Table,
      `SpectralMixing.Layers.Code, `SpectralMixing.Layers.Exact.enumerate,
      `A57.Search.search, `A57.Search.Key, `A57.Order.scalarList, `A57.Order.bases, `A57.Order.emit] do
    if computation.contains name then fail s!"Unexpected executable dependency on {name}"
  let program ← scan k #[`A57.Compute.listAll]
  for name in #[`A57.Compute.records, `A57.Compute.stream, `A57.Compute.walk, `A57.Compute.next,
      `A57.Compute.GoodQ, `A57.Compute.readKey, `A57.Compute.family, `A57.Compute.sums,
      `A57.Compute.pieces, `A57.Compute.pairs, `A57.Compute.solve, `A57.Compute.chart,
      `A57.Compute.Covers, `A57.Compute.Line, `A57.Compute.Include,
      `SpectralMixing.Layers.Exact.gramDet, `SpectralMixing.Layers.Exact.exactDet] do
    unless program.contains name do fail s!"Missing executable dependency on {name}"
  IO.println "Rational listing and charge use no Real, graph, spectrum, mixing target, earlier enumeration or abstract catalogue."
  -- Issue 161 distinguished an occurrence test and a count of trials
  -- from structural information about the graphs. Track both explicitly.
  for n in previous do
    let _ ← lookup k n
  let boundary ← scan k #[`A57.Boundary.number, `A57.Boundary.Data.survivors,
      `A57.Boundary.unmarked, `A57.Boundary.labelledTotal]
  for n in previous ++ forbidden ++ #[`SpectralMixing.Modes, `A57.Boundary.Extension.frame,
      `A57.Boundary.Extension.matrix, `A57.Boundary.Extension.graph,
      `SpectralMixing.Layers.Exact.enumerate] do
    if boundary.contains n then fail s!"Unexpected boundary input dependency on {n}"
  for n in #[`A57.Boundary.Word, `A57.Boundary.Data.record, `A57.Boundary.Data.Compatible,
      `A57.Boundary.Data.weight, `A57.Boundary.Data.pool, `A57.Boundary.Data.Perp,
      `A57.Boundary.Data.shift, `A57.Boundary.Data.Profile, `A57.Boundary.Data.walks] do
    unless boundary.contains n do fail s!"Missing boundary input dependency on {n}"
  IO.println "The word count, subgroup selection, canonical tables and labelled total use no graph, frame, mixing target or previous search."
  let rationalWord ← scan k #[`A57.Hankel.total]
  for n in previous ++ forbidden ++ #[`Real, `SpectralMixing.Modes, `SpectralMixing.Layers.Exact.enumerate,
      `A57.Boundary.Data, `A57.Boundary.multiplicity, `A57.Boundary.number, `A57.Boundary.marked,
      `A57.Hankel.Choices.M, `A57.Hankel.Model, `A57.Hankel.columns] do
    if rationalWord.contains n then fail s!"Unexpected rational word dependency on {n}"
  for n in #[`A57.Boundary.Word, `A57.Hankel.evaluate, `A57.Hankel.layout, `A57.Hankel.form,
      `A57.Hankel.choose, `A57.Hankel.solve, `A57.Hankel.positive, `A57.Hankel.inspector,
      `A57.Hankel.plan, `A57.Hankel.directions, `A57.Hankel.residue, `A57.Hankel.Between,
      `A57.Hankel.Space.hits, `A57.Hankel.Space.pool, `A57.Hankel.Space.selectSupports,
      `A57.Hankel.Space.Safe, `A57.Hankel.Space.Compatible] do
    unless rationalWord.contains n do fail s!"Missing rational word input {n}"
  IO.println "Rational count uses no Real, graph, spectrum, mixing target, output matrix or previous enumeration."
  let boundaryProof ← scan k #[`A57.Hankel.criterion, `A57.Hankel.labelled_count,
      `A57.Boundary.criterion, `A57.Boundary.labelled_count,
      `A57.Boundary.unmarked_count, `A57.Boundary.labelled_graphs, `A57.Boundary.automorphism_count]
  for n in previous do
    if boundaryProof.contains n then fail s!"Unexpected previous search in the boundary proof at {n}"
  let results := #[`A57.Questions.orders, `A57.Questions.four_and_four,
      `A57.Questions.beyond_cycle, `A57.four_state_witness, `A57.four_state_powers,
      `A57.four_state_orders, `A57.four_state_asymptotic, `A57.four_state_count,
      `A57.repeated_orders, `A57.repeated_gap, `A57.unbounded_states,
      `A57.prescribed_states, `A57.many_orders, `A57.power_orders, `A57.powers_of_two,
      `A57.three_orders, `A57.five_orders, `A57.order_count, `A57.which_orders,
      `A57.quadratic_order, `A57.quadratic_classes, `A57.full_degree_order, `A57.quartic_order,
      `A57.prime_order, `A57.Signs.two_state_sizes, `A57.Signs.twenty_order,
      `A57.eight_or_three, `A57.Signs.two_state_equal]
  let families ← scan k results
  for n in previous do
    if families.contains n then fail s!"Unexpected previous search in the graph results at {n}"
  IO.println "The counts, constructions and new order restrictions exclude the old occurrence coefficient, listing bound, sign-rigidity and four-block estimates."
  let singleOrder ← scan k #[`A57.Sizes.number]
  for n in forbidden ++ #[`A57.Sizes.total,
      `A57.Sizes.draw,
      `A57.Sizes.bits,
      `A57.Sizes.labelled,
      `A57.Sizes.input,
      `A57.Sizes.Score,
      `A57.Sizes.joint,
      `A57.Sizes.volume,
      `A57.Sizes.gramPoly,
      `A57.Sizes.Bound,
      `A57.Boundary.Data,
      `A57.Hankel.total,
      `A57.Order.coefficient_test,
      `A57.Compute.listAll,
      `SpectralMixing.Modes,
      `Real,
      `Matrix.rank,
      `Polynomial,
      `MvPolynomial,
      `SpectralMixing.Layers.Exact.enumerate] do
    if singleOrder.contains n then fail s!"Unexpected order formula dependency on {n}"
  for n in #[`A57.Sizes.number,
      `A57.Sizes.numberAt,
      `A57.Sizes.cell,
      `A57.Sizes.rowBelow,
      `A57.Sizes.connectedBelow,
      `A57.Sizes.below,
      `A57.Sizes.coefficient,
      `A57.Sizes.value,
      `A57.Sizes.cross,
      `A57.Sizes.wide,
      `A57.Sizes.anchored,
      `A57.Sizes.array,
      `A57.Sizes.zeros,
      `A57.Sizes.filterNumber,
      `A57.Sizes.strip,
      `A57.Sizes.atOrder,
      `A57.Sizes.slot,
      `A57.Sizes.place,
      `A57.Sizes.target,
      `A57.Sizes.Window.read,
      `A57.Sizes.base,
      `A57.Sizes.length,
      `A57.Sizes.cap] do
    unless singleOrder.contains n do fail s!"Missing order arithmetic at {n}"
  IO.println "The order formula uses integer determinants and arithmetic. No graph, binary input sum, search, polynomial ring, rank, Real or spectrum is used in its definition."
  let mustUse := #[
    (`A57.Questions.four_and_four, #[`A57.Witness.Example.solution,
      `A57.Witness.Example.verified, `A57.Witness.Masks.Valid.states, `A57.layer_size,
      `A57.Witness.Example.degrees, `A57.Witness.Masks.verify_sound]),
    (`A57.Questions.beyond_cycle, #[`A57.Witness.Double.powers, `A57.continuous_time_limit]),
    (`A57.Questions.orders, #[`A57.Questions.eventual, `A57.Questions.binary,
      `A57.Questions.triple, `A57.Questions.count_test, `A57.Witness.all_orders,
      `A57.Questions.quintuple, `A57.five_orders,
      `A57.power_orders, `A57.three_orders, `A57.TwoLayer.degree_of_block]),
    (`A57.five_orders, #[`A57.five_first, `A57.five_direct, `A57.Witness.Twenty.inner,
      `A57.Twenty.direct4, `A57.Twenty.direct5, `A57.Twenty.seed5, `A57.Twelve.pathCertified,
      `A57.Twelve.pathPrepared, `A57.Twelve.rising_inj, `A57.Twelve.preparedAt,
      `A57.TwoLayer.Seed.series, `A57.TwoLayer.Seed.fold_injective,
      `A57.TwoLayer.Seed.fold_core, `A57.TwoLayer.Seed.injective, `A57.TwoLayer.Seed.identify,
      `A57.TwoLayer.open_key, `A57.TwoLayer.Board.realization, `A57.TwoLayer.Board.connected,
      `A57.TwoLayer.Board.quadratic, `A57.TwoLayer.Board.equal_size, `A57.continuous_time_limit]),
    (`A57.quartic_order, #[`A57.full_degree_order, `A57.Peak.formula, `A57.Peak.resolution,
      `A57.Peak.equal_classes, `A57.Peak.sign_rows, `A57.four_dvd_of_sign_rows,
      `A57.Peak.states_lt_order, `A57.Order.recover, `A57.Order.nonregular_bound, `A57.Order.regular_root]),
    (`A57.quadratic_classes, #[`A57.quadratic_sides, `A57.Signs.Sides.halves]),
    (`A57.quadratic_order, #[`A57.quadratic_sides, `A57.Signs.Sides.orders,
      `A57.Signs.Sides.halves, `A57.Signs.Sides.triple_parity, `A57.Signs.Sides.few,
      `A57.Signs.Sides.at_most_ten, `A57.four_dvd_of_sign_rows]),
    (`A57.prime_order, #[`A57.Signs.two_state_sizes, `A57.Signs.Sides.irrational_few,
      `A57.Signs.Sides.Family.few, `A57.Signs.Sides.Family.bessel, `A57.Signs.Sides.cross,
      `A57.Signs.Sides.cross_ne, `A57.Signs.Sides.same_half, `A57.Signs.Sides.rest_zero,
      `A57.Signs.Sides.integer_bound, `A57.Signs.Sides.Patterns.divisible,
      `A57.Signs.two_lists, `A57.Signs.budget, `A57.Signs.twenty_order, `A57.Signs.Sides.twenty,
      `A57.Signs.Sides.Family.exact, `A57.Signs.Sides.card_orthogonal, `A57.Signs.Sides.lone_dot,
      `A57.Signs.Sides.block_bound, `A57.Signs.one_list, `A57.Signs.same_value]),
    (`A57.eight_or_three, #[`A57.Signs.two_state_equal, `A57.Signs.Sides.equal_sizes,
      `A57.Signs.Sides.unequal_simple, `A57.Signs.Sides.unequal_gap, `A57.Equal.settle,
      `A57.Equal.margins, `A57.Equal.row_loss, `A57.Equal.exact_rows,
      `A57.Signs.Sides.plane_loss, `A57.Signs.Sides.plane_entry, `A57.Equal.in_table,
      `A57.Signs.Sides.plane_floor, `A57.Signs.Sides.index_cross, `A57.Signs.Sides.planes_few,
      `A57.Signs.Sides.singles_many, `A57.Signs.Sides.kept_budget, `A57.Signs.Sides.singles_two,
      `A57.Signs.Sides.singles_one, `A57.Signs.Sides.single_parity, `A57.Signs.Sides.pair_cost,
      `A57.Signs.Sides.split_sum, `A57.Gap.cover, `A57.Signs.Sides.card_orthogonal,
      `A57.Signs.Sides.Patterns.divisible, `A57.Signs.one_list, `A57.Signs.two_lists,
      `A57.Signs.budget]),
    (`A57.four_state_powers, #[`A57.quartic_valencies, `A57.Witness.all_powers,
      `A57.Order.regular_root, `A57.degree_formula, `A57.continuous_time_limit]),
    (`A57.three_orders, #[`A57.Twelve.available,
      `A57.Twelve.started,
      `A57.Twelve.certified,
      `A57.Twelve.prepared,
      `A57.Twelve.direct3,
      `A57.Twelve.direct4,
      `A57.Twelve.seed3,
      `A57.Twelve.seed4,
      `A57.TwoLayer.Seed.identify,
      `A57.TwoLayer.Seed.injective,
      `A57.TwoLayer.Seed.diff_toggle,
      `A57.TwoLayer.Seed.upper,
      `A57.TwoLayer.decode,
      `A57.TwoLayer.Board.actual, `A57.TwoLayer.Board.realization,
      `A57.TwoLayer.Board.rank,
      `A57.TwoLayer.Board.connected,
      `A57.TwoLayer.Board.quadratic, `A57.TwoLayer.degree_of_block,
      `A57.TwoLayer.Board.state,
      `A57.TwoLayer.Board.count,
      `A57.TwoLayer.Board.equal_size,
      `A57.TwoLayer.Board.roots]),
    (`A57.powers_of_two, #[`A57.Powers.panels,
      `A57.Powers.initial,
      `A57.Powers.base1,
      `A57.Powers.base2,
      `A57.Powers.base3,
      `A57.Powers.base4,
      `A57.Powers.base5,
      `A57.Powers.start4,
      `A57.Powers.start5,
      `A57.TwoLayer.unpack_pair,
      `A57.Powers.Initial.step, `A57.Powers.Initial.close,
      `A57.TwoLayer.Seed.identify, `A57.TwoLayer.Seed.injective,
      `A57.TwoLayer.Seed.detect, `A57.TwoLayer.Seed.diff_toggle,
      `A57.TwoLayer.decode, `A57.TwoLayer.Board.realization,
      `A57.Powers.Ready.achieved,
      `A57.TwoLayer.Board.connected,
      `A57.TwoLayer.Board.roots,
      `A57.TwoLayer.Board.rank,
      `A57.TwoLayer.Board.state,
      `A57.TwoLayer.Board.count,
      `A57.Powers.degree,
      `A57.TwoLayer.Board.quadratic, `A57.TwoLayer.degree_of_block,
      `A57.TwoLayer.Board.equal_size]),
    (`A57.power_orders, #[`A57.TwoLayer.positive,
      `A57.TwoLayer.small,
      `A57.TwoLayer.relabel,
      `A57.Powers.panels,
      `A57.TwoLayer.Board.rank]),
    (`A57.odd_lift, #[`A57.Lift.common,
      `A57.Lift.pick,
      `A57.Lift.axis,
      `A57.Lift.center,
      `A57.Lift.primitive,
      `A57.Lift.cluster,
      `A57.Lift.alternatives,
      `A57.Lift.Grouped.mass,
      `A57.Lift.disjoint,
      `A57.Lift.contrast,
      `A57.Lift.link,
      `A57.Lift.top,
      `A57.Lift.ratio,
      `A57.Lift.approx,
      `A57.Lift.close,
      `A57.Lift.leftover,
      `A57.Lift.combine,
      `A57.Lift.identify,
      `A57.Lift.halve,
      `A57.Lift.split,
      `A57.Lift.content,
      `A57.Lift.four,
      `A57.Lift.shifted,
      `A57.Lift.powers_spec,
      `A57.Lift.expandAt_spec,
      `A57.Lift.pull_integer]),
    (`A57.spanning_permutation, #[`A57.Parts.cover,
      `A57.Parts.marriage,
      `A57.Parts.reduce,
      `A57.Parts.Short.impossible,
      `A57.Parts.Short.full,
      `A57.Parts.Short.uniform,
      `A57.Parts.Short.impossible_pair,
      `A57.Parts.no_excess,
      `A57.Parts.Short.constant,
      `A57.Parts.Short.sum_rows,
      `A57.Parts.Short.perron,
      `A57.Parts.Short.reached,
      `A57.Parts.nonintegral,
      `A57.Parts.Short.gap,
      `A57.Parts.supported,
      `A57.Parts.select,
      `A57.Parts.extend,
      `A57.Parts.outside,
      `A57.Parts.coincide]),
    (`A57.bipartite_odd, #[`A57.Parts.match_of_perm,
      `A57.Parts.match_of_involution,
      `A57.Parts.three_tree,
      `A57.Parts.three_path,
      `A57.Parts.Short.impossible]),
    (`A57.odd_cover, #[`A57.Parts.bound,
      `A57.Parts.disjoint_near,
      `A57.Parts.marriage,
      `A57.Parts.Short.impossible]),
    (`A57.prescribed_states, #[`A57.Spin.arbitrary,
      `A57.Spin.fixed_part,
      `A57.Spin.multiples,
      `A57.Spin.scaled_grid,
      `A57.Spin.ArrayData.grows,
      `A57.Spin.ArrayData.supply,
      `A57.Spin.ArrayData.action,
      `A57.Spin.ArrayData.read_sum,
      `A57.Spin.ArrayData.signs,
      `A57.Spin.ArrayData.identify,
      `A57.Spin.ArrayData.nonzero,
      `A57.Spin.Strip.read,
      `A57.Spin.Probe.read,
      `A57.Spin.Carrier.gives,
      `A57.Spin.Carrier.separate,
      `A57.Spin.Carrier.match_action,
      `A57.Spin.Layout.actual,
      `A57.Spin.Layout.full,
      `A57.Spin.Layout.connected,
      `A57.Spin.Layout.rank,
      `A57.Spin.Layout.regular,
      `A57.Spin.Layout.count,
      `A57.Spin.Layout.equal_size,
      `A57.Spin.high_degree,
      `A57.Spin.all_flips,
      `A57.Spin.level_injective]),
    (`A57.many_orders, #[`A57.Spin.Counting.many,
      `A57.Spin.Counting.down,
      `A57.Spin.Counting.ratio,
      `A57.Spin.Counting.compare,
      `A57.Spin.Counting.popular,
      `A57.Spin.Counting.via_primes,
      `A57.Spin.Counting.sparse,
      `A57.Spin.multiples,
      `A57.Spin.ArrayData.grows,
      `A57.Spin.Layout.actual]),
    (`A57.odd_states, #[`A57.Triple.Frame.impossible,
      `A57.Triple.Frame.thirteen,
      `A57.Triple.Frame.balance,
      `A57.Triple.Frame.common,
      `A57.Triple.Frame.gap,
      `A57.Triple.Frame.product,
      `A57.Triple.Frame.lower,
      `A57.Triple.Frame.exceptional,
      `A57.Triple.Frame.short,
      `A57.Triple.Frame.rational_sum,
      `A57.Triple.Frame.vanish,
      `A57.Triple.Frame.half,
      `A57.Triple.Frame.different,
      `A57.Triple.Frame.center_value,
      `A57.Triple.Frame.multiples,
      `A57.Triple.Frame.unequal,
      `A57.Triple.Frame.charge,
      `A57.Triple.Frame.single_bill,
      `A57.Triple.Frame.counted,
      `A57.Triple.Frame.pair_gap,
      `A57.Triple.Frame.band_unique,
      `A57.Triple.packing,
      `A57.Triple.cheap,
      `A57.Triple.unique_cost,
      `A57.Triple.residues,
      `A57.Triple.margin,
      `A57.Triple.exceptional_margin]),
    (`A57.full_degree_even, #[`A57.Peak.even_level,
      `A57.Peak.singleton,
      `A57.Peak.even_seen,
      `A57.Peak.balanced,
      `A57.Peak.signed_block,
      `A57.Peak.compare,
      `A57.Peak.basis,
      `A57.Peak.projected,
      `A57.Peak.profile,
      `A57.Peak.Hole.few,
      `A57.Peak.Hole.same_size,
      `A57.Peak.Hole.one,
      `A57.Peak.Hole.common,
      `A57.Peak.Hole.distribution,
      `A57.Peak.Hole.inj,
      `A57.Peak.Hole.divides,
      `A57.Peak.Hole.spaced,
      `A57.Peak.Hole.ground,
      `A57.Peak.Hole.convert_mass,
      `A57.Peak.spacing,
      `A57.Peak.apart,
      `A57.Peak.unique_of_spaced]),
    (`A57.binary_rank, #[`A57.Parity.absolute,
      `A57.Parity.compare_roots,
      `A57.Parity.model,
      `A57.Parity.place,
      `A57.Parity.charts,
      `A57.Parity.normalize,
      `A57.Parity.Chart.factors,
      `A57.Parity.Chart.eigen,
      `A57.Parity.Chart.value_spec,
      `A57.Parity.Chart.rank_joint,
      `A57.Parity.Chart.at_real,
      `A57.Parity.Chart.at_two,
      `A57.Parity.walk_square,
      `A57.Parity.rank_drop,
      `A57.Parity.rank_frobenius,
      `A57.Parity.full_minor,
      `A57.Parity.full_rows,
      `A57.Parity.Model.root_bound,
      `A57.Parity.Model.dim_le,
      `A57.Parity.Model.direction]),
    (`A57.odd_spectrum, #[`A57.Parity.binary_cases,
      `A57.Parity.model,
      `A57.Parity.cases_back,
      `A57.Parity.step_back,
      `A57.Parity.Model.cases,
      `A57.Parity.Model.one_case,
      `A57.Parity.Model.both_case,
      `A57.Parity.Model.pair_case,
      `A57.Parity.Model.multiplicities,
      `A57.Parity.Model.simple_zero,
      `A57.Parity.Model.unique,
      `A57.Parity.Model.one_direction,
      `A57.Parity.Model.expression,
      `A57.Parity.Model.degree_two,
      `A57.Parity.Model.swapped_count,
      `A57.Parity.Model.single_step,
      `A57.Parity.Model.one_value,
      `A57.Parity.Model.linear,
      `A57.Parity.Model.only_value,
      `A57.Parity.Model.two_step]),
    (`A57.which_orders, #[`A57.Sizes.number_eq,
      `A57.Sizes.numberAt_eq,
      `A57.Sizes.count_cell,
      `A57.Sizes.count_rowBelow,
      `A57.Sizes.count_connectedBelow,
      `A57.Sizes.count_below,
      `A57.Sizes.pass,
      `A57.Sizes.array_bits,
      `A57.Sizes.volume_int_zero,
      `A57.Sizes.physical_gain,
      `A57.Sizes.rank_gain,
      `A57.Sizes.compress_ker,
      `A57.Sizes.compress_diag,
      `A57.Sizes.directions,
      `A57.Sizes.cross_entry,
      `A57.Sizes.gain,
      `A57.Sizes.anchored_rank,
      `A57.Sizes.anchor_zero,
      `A57.Sizes.anchor_eq,
      `A57.Sizes.below_eq,
      `A57.Sizes.joint_bound,
      `A57.Sizes.volume_bound,
      `A57.Sizes.Bound.det,
      `A57.Sizes.Bound.prod_le,
      `A57.Sizes.Bound.sum_le,
      `A57.Sizes.wide_small,
      `A57.Sizes.anchor_small,
      `A57.Sizes.cross_small,
      `A57.Sizes.array_entry,
      `A57.Sizes.volume_map,
      `A57.Sizes.volume_zero,
      `A57.Sizes.row_basis,
      `A57.Sizes.independent_full,
      `A57.Sizes.sub_nonneg,
      `A57.Sizes.coefficient_eq,
      `A57.Sizes.value_eq,
      `A57.Sizes.volume_coeff,
      `A57.Sizes.digit_base,
      `A57.Sizes.digits,
      `A57.Sizes.zeros_eq,
      `A57.Sizes.weight_count,
      `A57.Sizes.remainder_lt,
      `A57.Sizes.binomial,
      `A57.Sizes.weight_nonneg,
      `A57.Sizes.Bound.eval,
      `A57.Sizes.collect_eq,
      `A57.Sizes.Window.exact_read,
      `A57.Sizes.window_bound,
      `A57.Sizes.window_term,
      `A57.Sizes.Window.power,
      `A57.Sizes.Window.sum,
      `A57.Sizes.total_mono,
      `A57.Sizes.filter_mono,
      `A57.Sizes.strip_eq,
      `A57.Sizes.sum_wt,
      `A57.Sizes.hit_iff,
      `A57.Sizes.hit,
      `A57.Sizes.slot_injective,
      `A57.Sizes.positive,
      `A57.walk_rank_iff,
      `A57.continuous_time_limit]),
    (`A57.order_count, #[`A57.Sizes.number_eq,
      `A57.walk_rank_iff]),
    (`A57.Sizes.shortcut, #[`A57.repeated_gap,
      `A57.repeated_order,
      `A57.Sizes.repeated_eq,
      `A57.Sizes.simple_eq,
      `A57.Sizes.cross_max,
      `A57.Sizes.tie_min,
      `A57.Sizes.ties_card,
      `A57.Sizes.tied_ker,
      `A57.Sizes.onto]),
    (`A57.repeated_gap, #[`A57.repeated_modes,
      `A57.Signs.Sides.small_cycle,
      `A57.Signs.Sides.bipartite_four,
      `A57.Signs.Sides.not_full,
      `A57.Signs.Sides.lower,
      `A57.Signs.Sides.equal_gap,
      `A57.Signs.Sides.unequal_gap,
      `A57.Signs.Sides.even_size,
      `A57.Signs.Sides.appears,
      `A57.Signs.Sides.within_budget,
      `A57.Signs.Sides.exact_cost,
      `A57.Signs.Sides.saved,
      `A57.Signs.Sides.integer_sum,
      `A57.Signs.Sides.plane_sum,
      `A57.Signs.Sides.both_sides,
      `A57.Signs.Sides.correct_tag,
      `A57.Signs.decompose_cross,
      `A57.Gap.equal_table,
      `A57.Gap.twice_table,
      `A57.Gap.other_table,
      `A57.Gap.in_table,
      `A57.Gap.cover]),
    (`A57.repeated_endpoint, #[`A57.repeated_modes,
      `A57.Signs.Sides.unequal_gap,
      `A57.Signs.Sides.ceiling,
      `A57.Gap.unequal_margin]),
    (`A57.symmetry_order, #[`A57.free_symmetry,
      `A57.Order.free_action,
      `A57.Order.divides_of_free,
      `A57.Signs.two,
      `A57.Signs.Sides.Patterns.free,
      `A57.Signs.Sides.Action.free,
      `A57.Signs.Sides.Action.lower,
      `A57.Signs.Sides.Action.small,
      `A57.Signs.Sides.Action.cubic,
      `A57.Signs.Sides.Action.local_estimate,
      `A57.Signs.Sides.Action.dimension,
      `A57.Signs.Sides.preserves,
      `A57.Signs.character]),
    (`A57.two_state_order, #[`A57.Signs.Sides.Patterns.divisible,
      `A57.Signs.Sides.patterns,
      `A57.Signs.Sides.plane,
      `A57.Signs.Sides.orthogonal,
      `A57.Signs.Sides.many,
      `A57.Signs.Sides.same_parity,
      `A57.Signs.budget,
      `A57.Signs.two_lists]),
    (`A57.repeated_order, #[`A57.Signs.repeated,
      `A57.Signs.two,
      `A57.Signs.Sides.Patterns.count]),
    (`A57.Hankel.top_eq, #[`A57.Hankel.exists_pivot,
      `A57.Hankel.pivot,
      `A57.Hankel.minor,
      `A57.Hankel.count_eq,
      `A57.Hankel.labelled,
      `A57.Hankel.everything,
      `A57.Hankel.Model.validate,
      `A57.Hankel.Model.produces,
      `A57.Hankel.Model.exhausted,
      `A57.Hankel.Model.belongs,
      `A57.Hankel.Choices.injective,
      `A57.Hankel.Choices.produces,
      `A57.Hankel.Model.realize,
      `A57.Hankel.Model.time_rank,
      `A57.Hankel.Model.connected,
      `A57.Hankel.Model.fixed,
      `A57.Hankel.Model.record,
      `A57.Hankel.Model.mixing,
      `A57.Hankel.Space.capacity,
      `A57.Hankel.Space.pair,
      `A57.Hankel.residue_test,
      `A57.Hankel.orthogonal,
      `A57.Hankel.positive_iff,
      `A57.Hankel.profile,
      `A57.Hankel.spectral_iff,
      `A57.Hankel.between_iff,
      `A57.Hankel.point_map,
      `A57.Hankel.kernel,
      `A57.Boundary.labelled_count,
      `A57.Boundary.force_binary,
      `A57.Boundary.Extension.controls]),
    (`A57.Hankel.criterion, #[`A57.Hankel.total_eq,
      `A57.Hankel.evaluate_eq,
      `A57.Hankel.run_eq,
      `A57.Hankel.short_pivot,
      `A57.Hankel.short_basis,
      `A57.Hankel.Prefix.pair,
      `A57.Hankel.at_pivot,
      `A57.Hankel.top_eq,
      `A57.Boundary.criterion,
      `A57.walk_rank_iff]),
    (`A57.Hankel.labelled_count, #[`A57.Hankel.evaluate_eq,
      `A57.Hankel.count_eq,
      `A57.Hankel.Model.realize,
      `A57.Hankel.Model.binary,
      `A57.Hankel.Model.choice,
      `A57.Hankel.choices_card]),
    (`A57.Boundary.unmarked_count, #[`A57.Boundary.unmarked_bijection,
      `A57.Boundary.graphTable_iff,
      `A57.Boundary.Extension.canonical_iff,
      `A57.Boundary.Views.same_table,
      `A57.Boundary.Views.recover,
      `A57.Boundary.Views.Spans.test,
      `A57.Boundary.Extension.controls,
      `A57.Boundary.Views.exact_entry,
      `A57.Boundary.matrices,
      `A57.Boundary.force_binary]),
    (`A57.Boundary.automorphism_count, #[`A57.Boundary.Views.automorphisms,
      `A57.Boundary.Views.same_table,
      `A57.Boundary.Views.moves,
      `A57.Boundary.Views.determined,
      `A57.Boundary.Extension.controls]),
    (`A57.Boundary.labelled_graphs, #[`A57.Boundary.Labelled.total,
      `A57.Boundary.Labelled.split,
      `A57.Boundary.Labelled.sum_fibre,
      `A57.Boundary.Labelled.exists_record,
      `A57.Boundary.Data.everything,
      `A57.Boundary.Data.unique_output,
      `A57.Boundary.Extension.markings,
      `A57.Boundary.Endpoints.cardinal,
      `A57.Boundary.Extension.size_eq,
      `A57.Boundary.Recovery.recover_at]),
    (`A57.repeated_orders, #[`A57.Witness.Double.Design.primary_disc,
      `A57.Witness.Double.Design.cover_valid,
      `A57.Witness.Double.Design.nonsquare,
      `A57.Witness.Double.Design.track,
      `A57.Witness.Double.Design.isolated,
      `A57.Witness.Double.Design.center_record,
      `A57.Witness.Double.Design.binary,
      `A57.Witness.Double.Design.adjacency,
      `A57.Witness.Double.Design.regular,
      `A57.Witness.Double.Design.connected,
      `A57.Witness.Double.Design.same_side,
      `A57.Witness.Double.Design.distinct_sides,
      `A57.Witness.Double.Design.rank,
      `A57.Witness.Double.Design.state_count,
      `A57.Witness.Double.Design.double_roots,
      `A57.Witness.Double.Design.repeated,
      `A57.Witness.Double.family,
      `A57.Witness.Double.powers,
      `A57.Witness.Double.W_mark,
      `A57.Witness.Double.score_prefix,
      `A57.Witness.Double.Design.recorded_rest,
      `A57.Witness.Double.Design.W_primary,
      `A57.Witness.Double.Design.W_common,
      `A57.Witness.Double.Design.W_secondary,
      `A57.Witness.Double.Design.read_back,
      `A57.Witness.Double.odd_exponent,
      `A57.Witness.Double.square_lift,
      `A57.Witness.Double.Design.projection,
      `A57.Witness.Double.Design.twice,
      `A57.Witness.Double.Design.same_frequency,
      `A57.Witness.Double.Design.actual,
      `A57.Witness.Double.pair_eq,
      `A57.Witness.Double.Design.small_layout,
      `A57.Witness.Double.Design.common_support,
      `A57.Witness.Double.Design.main_abs,
      `A57.Witness.Double.Design.secondary_ok,
      `A57.Witness.Double.Design.center_trace,
      `A57.Witness.Double.Design.trace_active,
      `A57.Witness.Double.Design.magnitudes,
      `A57.Witness.Double.Design.center_eq,
      `A57.Witness.Double.Design.scalar_eq,
      `A57.Witness.Double.Design.W_boost,
      `A57.Witness.Double.Design.auxiliary_abs,
      `A57.Witness.Double.Design.strength_odd,
      `A57.Witness.Double.W_sheet,
      `A57.Witness.Double.free_width,
      `A57.Witness.Double.series_prefix,
      `A57.Witness.Double.Design.W_auxiliaryTerm,
      `A57.Witness.Double.test_flags,
      `A57.Witness.Double.Design.unique_term,
      `A57.continuous_time_limit]),
    (`A57.four_state_bound, #[`A57.Witness.JointLift.presence,
      `A57.Witness.JointLift.magnitude,
      `A57.Witness.JointLift.decode,
      `A57.Witness.JointLift.Chain.fibers,
      `A57.Witness.JointLift.Chain.tight,
      `A57.Witness.JointLift.Allocation.absolute,
      `A57.Witness.JointLift.Allocation.capacity,
      `A57.Witness.JointLift.reduced,
      `A57.Witness.JointLift.Channels.original,
      `A57.Witness.JointLift.Channels.recover,
      `A57.Witness.JointLift.packet,
      `A57.Witness.JointLift.Channels.agreement,
      `A57.Witness.JointLift.Channels.large,
      `A57.Witness.JointLift.Channels.read,
      `A57.Witness.JointLift.twice_valid,
      `A57.Witness.JointLift.twice_key,
      `A57.Witness.JointLift.Band.eigen,
      `A57.Witness.JointLift.response,
      `A57.Witness.JointLift.materialize,
      `A57.Witness.JointLift.Channels.crossings,
      `A57.Witness.JointLift.registered,
      `A57.Witness.JointLift.inside,
      `A57.Witness.JointLift.read_both,
      `A57.Witness.JointLift.realize,
      `A57.Witness.JointLift.Crossings.graph_four,
      `A57.Witness.JointLift.prepare,
      `A57.Witness.JointLift.layout,
      `A57.Witness.JointLift.fixed,
      `A57.Witness.JointLift.interval,
      `A57.Witness.JointLift.at_scale,
      `A57.Witness.JointLift.put_code,
      `A57.Witness.JointLift.next_fiber,
      `A57.Witness.JointLift.select,
      `A57.Witness.JointLift.combined,
      `A57.Witness.JointLift.weighted,
      `A57.Witness.JointLift.Channels.underlying,
      `A57.Witness.JointLift.Channels.first,
      `A57.Witness.JointLift.Channels.second,
      `A57.Witness.JointLift.Crossings.resolve,
      `A57.Witness.JointLift.fit,
      `A57.Witness.JointLift.place,
      `A57.Witness.JointLift.Allocation.register,
      `A57.Witness.Short.Window.separate,
      `A57.Witness.Seed.table,
      `A57.Witness.Seed.recover_small,
      `A57.Witness.Seed.compatible_big,
      `A57.Witness.Seed.compatible_small,
      `A57.Witness.FourTypes.connected,
      `A57.continuous_time_limit,
      `A57.Witness.JointLift.formula,
      `A57.Witness.JointLift.improved,
      `A57.Witness.all_orders]),
    (`A57.four_state_asymptotic, #[`A57.Witness.JointLift.presence,
      `A57.Witness.JointLift.magnitude,
      `A57.Witness.JointLift.decode,
      `A57.Witness.JointLift.Chain.fibers,
      `A57.Witness.JointLift.Chain.tight,
      `A57.Witness.JointLift.Allocation.absolute,
      `A57.Witness.JointLift.Allocation.capacity,
      `A57.Witness.JointLift.reduced,
      `A57.Witness.JointLift.Channels.original,
      `A57.Witness.JointLift.Channels.recover,
      `A57.Witness.JointLift.packet,
      `A57.Witness.JointLift.Channels.agreement,
      `A57.Witness.JointLift.Channels.large,
      `A57.Witness.JointLift.Channels.read,
      `A57.Witness.JointLift.twice_valid,
      `A57.Witness.JointLift.twice_key,
      `A57.Witness.JointLift.Band.eigen,
      `A57.Witness.JointLift.response,
      `A57.Witness.JointLift.materialize,
      `A57.Witness.JointLift.Channels.crossings,
      `A57.Witness.JointLift.registered,
      `A57.Witness.JointLift.inside,
      `A57.Witness.JointLift.read_both,
      `A57.Witness.JointLift.realize,
      `A57.Witness.JointLift.Crossings.graph_four,
      `A57.Witness.JointLift.prepare,
      `A57.Witness.JointLift.layout,
      `A57.Witness.JointLift.fixed,
      `A57.Witness.JointLift.interval,
      `A57.Witness.JointLift.at_scale,
      `A57.Witness.JointLift.put_code,
      `A57.Witness.JointLift.next_fiber,
      `A57.Witness.JointLift.select,
      `A57.Witness.JointLift.combined,
      `A57.Witness.JointLift.weighted,
      `A57.Witness.JointLift.Channels.underlying,
      `A57.Witness.JointLift.Channels.first,
      `A57.Witness.JointLift.Channels.second,
      `A57.Witness.JointLift.Crossings.resolve,
      `A57.Witness.JointLift.fit,
      `A57.Witness.JointLift.place,
      `A57.Witness.JointLift.Allocation.register,
      `A57.Witness.Short.Window.separate,
      `A57.Witness.Seed.table,
      `A57.Witness.Seed.recover_small,
      `A57.Witness.Seed.compatible_big,
      `A57.Witness.Seed.compatible_small,
      `A57.Witness.FourTypes.connected,
      `A57.continuous_time_limit,
      `A57.Witness.JointLift.multiplier,
      `A57.Witness.JointLift.cost,
      `A57.Witness.JointLift.tradeoff,
      `A57.Witness.JointLift.sparse_orders,
      `A57.Witness.JointLift.asymptotic,
      `A57.Witness.Golay.blend_support,
      `A57.Witness.Golay.gram_mix,
      `A57.Witness.Golay.times_ten,
      `A57.Witness.Golay.powers,
      `A57.Witness.Golay.factor,
      `A57.Witness.Golay.cover_five,
      `A57.Witness.Golay.summand,
      `A57.Witness.Golay.sparse,
      `A57.Witness.Golay.thin,
      `A57.Witness.Golay.ten_coeff,
      `A57.Witness.Golay.transfer,
      `A57.Witness.Golay.lift_five,
      `A57.Witness.Golay.toggle_five,
      `A57.Witness.Jordan.Operators.ortho_matrix]),
    (`A57.four_state_count, #[`A57.Witness.Many.central_bound,
      `A57.Witness.Many.plentiful,
      `A57.Witness.Many.plenty,
      `A57.Witness.Many.pick,
      `A57.Witness.Many.accumulate,
      `A57.Witness.Many.finite_matrix,
      `A57.Witness.Many.Grid.ortho,
      `A57.Witness.Many.Grid.possibilities,
      `A57.Witness.Many.Grid.action,
      `A57.Witness.Many.Grid.changed,
      `A57.Witness.Many.Grid.change_action,
      `A57.Witness.Many.Grid.tile_action,
      `A57.Witness.Many.Route.next_size,
      `A57.Witness.Many.Route.modulus,
      `A57.Witness.Many.Route.digit,
      `A57.Witness.Many.Route.extract,
      `A57.Witness.Many.widen,
      `A57.Witness.Many.wordbook,
      `A57.Witness.Many.Route.book,
      `A57.Witness.Many.Route.Book.readable,
      `A57.Witness.Many.Route.even_total,
      `A57.Witness.Many.Route.adjust_read,
      `A57.Witness.Many.Route.Book.one,
      `A57.Witness.Many.Route.Book.matched,
      `A57.Witness.Many.Route.Book.pattern_abs,
      `A57.Witness.Many.Route.four_tax,
      `A57.Witness.Many.Route.Book.action,
      `A57.Witness.Many.Route.Book.transform,
      `A57.Witness.Many.Route.Book.recover,
      `A57.Witness.Many.Route.Book.bounded,
      `A57.Witness.Many.Stencil.spectrum,
      `A57.Witness.Many.Link.recover,
      `A57.Witness.Many.Pairing.agreement,
      `A57.Witness.Many.Pairing.read,
      `A57.Witness.Many.Pairing.crossings,
      `A57.Witness.Many.Route.Book.unsigned,
      `A57.Witness.Many.Route.Book.reading,
      `A57.Witness.Many.Route.Book.readable_shift,
      `A57.Witness.Many.Route.Book.distinguish,
      `A57.Witness.Many.Route.Book.layer,
      `A57.Witness.Many.Route.Book.internal,
      `A57.Witness.Many.Route.connect,
      `A57.Witness.Many.Paths.attach,
      `A57.Witness.Many.Paths.read_both,
      `A57.Witness.Many.Paths.realize,
      `A57.Witness.Many.Paths.layout,
      `A57.Witness.Many.Route.reserve,
      `A57.Witness.Many.Route.tickets,
      `A57.Witness.Many.Sized.order,
      `A57.Witness.Many.Sized.top,
      `A57.Witness.Many.normalize_length,
      `A57.Witness.Many.many_factors,
      `A57.Witness.Many.sparse_size,
      `A57.Witness.Many.distinct,
      `A57.Witness.Many.ratio,
      `A57.Witness.Many.round_down,
      `A57.Witness.Many.compare_order,
      `A57.Witness.Many.many,
      `A57.Witness.Many.Grid.full_action,
      `A57.Witness.Many.Grid.reflect,
      `A57.Witness.Many.Grid.tile_binary,
      `A57.Witness.Many.Grid.local_action,
      `A57.Witness.Many.Route.views,
      `A57.Witness.Many.Route.even_rest,
      `A57.Witness.Many.Route.Book.dormant,
      `A57.Witness.Many.Route.Book.corrected,
      `A57.Witness.Many.Route.Book.at_most,
      `A57.Witness.Many.Route.Book.bits,
      `A57.Witness.Many.Route.Book.tile_sum,
      `A57.Witness.Many.Route.Book.divisible,
      `A57.Witness.Many.Route.total_abs,
      `A57.Witness.Many.Route.Book.amount,
      `A57.Witness.Many.Pairing.merge,
      `A57.Witness.Many.Pairing.first,
      `A57.Witness.Many.Pairing.second,
      `A57.Witness.Many.Pairing.large,
      `A57.Witness.Many.Route.pivot,
      `A57.Witness.Many.Paths.fit,
      `A57.Witness.Many.Axis.covered,
      `A57.Witness.Many.Sized.gap,
      `A57.Witness.Many.Grid.lower,
      `A57.Witness.Many.Grid.upper,
      `A57.Witness.JointLift.presence,
      `A57.Witness.JointLift.decode,
      `A57.Witness.JointLift.Chain.fibers,
      `A57.Witness.JointLift.Chain.tight,
      `A57.Witness.JointLift.twice_valid,
      `A57.Witness.JointLift.twice_key,
      `A57.Witness.JointLift.Band.eigen,
      `A57.Witness.JointLift.prepare,
      `A57.Witness.JointLift.Crossings.graph_four,
      `A57.Witness.JointLift.Crossings.resolve,
      `A57.Witness.JointLift.rise,
      `A57.Witness.JointLift.multiplier,
      `A57.Witness.Short.Window.separate,
      `A57.Witness.Seed.table,
      `A57.Witness.Seed.recover_small,
      `A57.Witness.Seed.compatible_big,
      `A57.Witness.Seed.compatible_small,
      `A57.Witness.Golay.thin,
      `A57.Witness.Jordan.Operators.ortho_matrix,
      `A57.Witness.FourTypes.connected,
      `A57.continuous_time_limit]),
    (`A57.four_state_orders, #[`A57.Witness.Signals.reverse_sum,
      `A57.Witness.Signals.last_back,
      `A57.Witness.Seed.equation,
      `A57.Witness.Seed.Normalized.recover,
      `A57.Witness.Seed.Normalized.read,
      `A57.Witness.Seed.table,
      `A57.Witness.Short.enter,
      `A57.Witness.Short.pass,
      `A57.Witness.Short.invariant,
      `A57.Witness.Short.weave_sum,
      `A57.Witness.Short.mask_sum,
      `A57.Witness.Short.higher_sum,
      `A57.Witness.Short.address_sum,
      `A57.Witness.Short.initial_sum,
      `A57.Witness.Short.corrected,
      `A57.Witness.Short.formula,
      `A57.Witness.Short.digit_inj,
      `A57.Witness.Short.recover_seed,
      `A57.Witness.Short.Window.separate,
      `A57.Witness.Short.Start.distinct,
      `A57.Witness.Short.Start.powers,
      `A57.Witness.Short.Start.supply,
      `A57.Witness.Golay.golay,
      `A57.Witness.Golay.fill,
      `A57.Witness.Golay.ten_coeff,
      `A57.Witness.Golay.ten,
      `A57.Witness.Golay.grow_ten,
      `A57.Witness.Golay.compact,
      `A57.Witness.Golay.high_bits,
      `A57.Witness.Golay.best,
      `A57.Witness.Jordan.System.exists_system,
      `A57.Witness.Jordan.Operators.op_ortho,
      `A57.Witness.Jordan.Operators.signs_matrix,
      `A57.Witness.Jordan.construct,
      `A57.Witness.scale_exists,
      `A57.Witness.extend_order,
      `A57.Witness.all_powers,
      `A57.Witness.all_orders,
      `A57.Witness.Base.hadamard,
      `A57.Witness.Tiles.encode,
      `A57.Witness.Jordan.extend,
      `A57.Witness.Jordan.grow_sign,
      `A57.Witness.Jordan.Operators.sum_square,
      `A57.Witness.Jordan.Operators.ortho_matrix,
      `A57.Witness.FourTypes.connected,
      `A57.continuous_time_limit]),
    (`A57.Witness.Base.hadamard, #[`A57.Witness.Hadamard.action,
      `A57.Witness.Displacements.eigen,
      `A57.Witness.Base.unique,
      `A57.Witness.Base.multiplication,
      `A57.Witness.Placement.constant_sum,
      `A57.Witness.Tiles.encode,
      `A57.Witness.Encoded.distinct,
      `A57.Witness.Tiles.even_sum,
      `A57.Witness.Tiles.bent_sum,
      `A57.Witness.Placement.exists_of_card,
      `A57.Witness.Placement.clear,
      `A57.Witness.Base.action,
      `A57.Witness.Resolution.simple,
      `A57.Witness.FourTypes.connected,
      `A57.continuous_time_limit]),
    (`A57.four_state_witness, #[`A57.Witness.Example.verified, `A57.Witness.Masks.verify_sound,
      `A57.Witness.collect_sound, `A57.Witness.fft_correct, `A57.Witness.Block.Good.nonsquare,
      `A57.Witness.Block.minimal, `A57.Witness.Block.profile, `A57.Witness.Transform.columns,
      `A57.Witness.Transform.action, `A57.Witness.Masks.Valid.connected,
      `A57.Witness.Masks.Valid.rank, `A57.Witness.Masks.Valid.state_count,
      `A57.Witness.Masks.Valid.simple_roots, `A57.Witness.Masks.Valid.quartic,
      `A57.continuous_time_limit]),
    (`A57.Boundary.criterion, #[`A57.Boundary.Data.count, `A57.Boundary.Data.term_bound,
      `A57.Boundary.Data.determination, `A57.Boundary.matrices, `A57.Boundary.Recovery.recover,
      `A57.Boundary.force_binary, `A57.Boundary.Extension.rank, `A57.Boundary.Extension.connected,
      `A57.walk_rank_iff, `A57.continuous_time_limit]),
    (`A57.Boundary.labelled_count, #[`A57.Boundary.Data.labelled, `A57.Boundary.motion,
      `A57.Boundary.Extension.marked, `A57.Boundary.Recovery.recover_at, `A57.Boundary.Data.count,
      `A57.Boundary.Data.annihilator, `A57.Boundary.Data.generate, `A57.Boundary.Extension.rigid]),
    (`A57.Boundary.Data.marked_classes, #[`A57.Boundary.Extension.marked_iso,
      `A57.Boundary.Data.separates, `A57.Boundary.Data.spanning]),

    (`A57.scalar_outputs, #[`A57.Order.scalarList_graphs, `A57.Order.scalarList_eq,
      `A57.Order.all_graphs, `A57.walk_rank_iff, `A57.continuous_time_limit]),
    (`A57.factors, #[`A57.Order.reducible, `A57.Order.equal_degrees, `A57.Order.nonregular_bound,
      `A57.degree_formula, `A57.Order.regular_root, `A57.Order.eigenvalue_degree, `A57.walk_rank_iff]),
    (`A57.Order.Seed.determines, #[`A57.Order.Seed.mem_roots]),
    (`A57.Order.scalarList_eq, #[`A57.Order.scalar_diagrams, `A57.Order.Diagram.from_levels,
      `A57.Order.RootCode.height_mem, `A57.Order.RootCode.slope_mem, `A57.Order.RootCode.recover_field,
      `A57.Order.RootCode.realPlace_bijective, `A57.Order.RootCode.all_roots,
      `A57.Order.RootCode.all_scales, `A57.Order.RootCode.basic_square, `A57.Order.Seed.screen,
      `A57.Order.Seed.capacity, `A57.Order.Seed.room, `A57.Order.block_mass, `A57.Order.Seed.row_sign,
      `A57.Order.Seed.degree_sum]),
    (`A57.listing, #[`A57.Compute.listed_eq, `A57.Compute.work_bound,
      `A57.Compute.list_length, `A57.Compute.leading, `A57.Compute.fewer_than_census,
      `A57.Compute.Comparison.census, `A57.Compute.beats, `A57.Compute.log_small]),
    (`A57.FourFrame.extracted, #[`A57.FourFrame.key_eq, `A57.FourFrame.outputs,
      `A57.FourFrame.selects, `A57.FourFrame.nearest, `A57.FourFrame.collision_bits,
      `A57.Compute.family_eq]),
    (`A57.FourFrame.atoms, #[`A57.Marked.atom_iff, `A57.Marked.Nearest.tie,
      `A57.FourFrame.loop, `A57.FourFrame.read]),
    (`A57.arbitrary_basis, #[`A57.Order.all_bases, `A57.Order.one_block, `A57.Order.all_energies,
      `A57.Order.block_iff, `A57.Order.Packet.matrices, `A57.Order.all_graphs, `A57.walk_rank_iff]),
    (`A57.FourFrame.cycle_bases, #[`A57.Order.all_energies, `A57.FourFrame.occurs]),
    (`A57.FourFrame.coefficient_both, #[`A57.FourFrame.coefficient_cycle,
      `A57.FourFrame.evaluate_cycle, `A57.FourFrame.visible_at_axis, `A57.Reduction.expansion]),
    (`A57.catalogue, #[`A57.arbitrary_basis, `A57.which_bases, `A57.scalar_outputs, `A57.Order.scalarList_frames,
      `A57.Order.basis_criterion, `A57.Order.coefficient_test,
      `A57.Order.all_for_basis, `A57.Order.Packet.bijection, `A57.rational_outputs,
      `A57.primitive_walk, `A57.walk_rank_iff, `A57.continuous_time_limit]),
    (`A57.Compute.listed_eq, #[`A57.Compute.walk_eq, `A57.Compute.keys_eq, `A57.Search.generates,
      `A57.Search.has_key, `A57.Order.RootCode.shifted_whole, `A57.Order.RootCode.shifted_injective,
      `A57.Search.Profile.listed, `A57.Compute.family_eq, `A57.Compute.chart_exists,
      `A57.Compute.grow_complete, `A57.Compute.piece_sound, `A57.Compute.ball_complete,
      `A57.Compute.local_iff_test, `A57.Compute.covers_iff, `A57.Compute.line_iff]),
    (`A57.Compute.work_bound, #[`A57.Compute.trials_chart_le, `A57.Compute.total_le,
      `A57.Compute.stream_le, `A57.Compute.walk_eq, `A57.Search.trials_bound,
      `A57.Search.Plan.visits_bound, `A57.Search.saving, `A57.Search.Test.extensions,
      `A57.Search.Test.find, `A57.Search.four_blocks, `A57.Search.count_forks]),
    (`A57.Order.basis_criterion, #[`A57.Order.Diagram.frames, `A57.Order.Diagram.catalogues,
      `A57.Order.RootCode.catalogue_frames, `A57.Order.RootCode.pass_frame,
      `A57.Order.RootCode.obstruction_iff, `A57.Order.RootCode.mem_pieces, `A57.Marked.reduction,
      `A57.Order.RootCode.recovered, `A57.Order.RootCode.subgroup_good,
      `A57.Order.Pool.group_finite, `A57.Order.Diagram.finite_parameters]),
    (`A57.Order.physical, #[`A57.Order.RootCode.walk, `A57.Order.RootCode.selected_eq,
      `A57.Order.RootCode.mem_sums, `A57.Order.RootCode.limit_nearest, `A57.Marked.Nearest.built,
      `A57.Order.Pool.integral, `A57.Order.RootCode.point_defined, `A57.walk_rank_iff,
      `A57.continuous_time_limit, `SpectralMixing.timeAverage_eq]),
    (`A57.Order.Packet.bijection, #[`A57.Order.Packet.isomorphic, `A57.Order.RootCode.iso_iff,
      `A57.Order.RootCode.matches_iff, `A57.Order.Packet.generates, `A57.Order.physical]),
    (`A57.Order.RootCode.independent_signs, #[`A57.Order.RootCode.factorization,
      `A57.Order.RootCode.product_surjective, `A57.Order.RootCode.idempotent_mem,
      `A57.Order.RootCode.pseudoinverse]),
    (`A57.Order.RootCode.trace_average, #[`A57.Order.RootCode.trace_sum, `Algebra.trace,
      `SpectralMixing.Modes.Split.feature_eq, `SpectralMixing.timeAverage_eq]),
    (`A57.Order.RootCode.field_iso_iff, #[`A57.Order.RootCode.identification,
      `A57.Order.RootCode.permutes, `A57.Order.RootCode.all_places]),
    (`A57.Order.RootCode.family_iff, #[`A57.Order.RootCode.Aligned.family,
      `A57.Order.RootCode.match_of_transport, `A57.Order.RootCode.identification]),
    (`A57.Order.eigenvalue_degree, #[`A57.Order.choose_code, `A57.Order.RootCode.states_bound,
      `A57.Order.RootCode.generated_by_energy, `A57.Order.RootCode.degree_bound]),
    (`A57.Order.order_dvd_level, #[`A57.Order.free_action, `A57.Order.RootCode.Interior.free,
      `A57.Order.RootCode.rows_iff]),
    (`A57.Order.RootCode.balance, #[`A57.Order.Quadratic.Roots.mass,
      `A57.Order.Quadratic.Roots.galois, `A57.Order.RootCode.orthogonal_aut]),
    (`A57.Order.RootCode.class_levels, #[`A57.Order.Quadratic.Roots.many_levels,
      `A57.Order.Quadratic.Roots.average, `A57.Order.RootCode.root_system])]
  for (n,needed) in mustUse do
    let .thmInfo _ ← lookup k n | fail s!"Expected structural theorem {n}"
    let cluster ← scan k #[n]
    for d in needed do
      unless cluster.contains d do fail s!"Missing structural dependency of {n} on {d}"
    summarize (toString n) cluster
    (← IO.getStdout).flush

  let entirety ← scan k roots true
  summarize "All project declarations, including generated code" entirety
  let proofs ← scan k thmRoots
  summarize "All project theorem roots" proofs
  for name in modes do
    if proofs.contains name then fail s!"Compiler entry in proof dependencies {name}"
  IO.println "No project theorem depends on partial or unsafe code."
  let ds ← scan k safe
  summarize s!"{safe.size} safe project roots" ds
  replayChecked ds

end DependencyAudit

def main (args : List String) : IO Unit := do
  match args with
  | [] => DependencyAudit.audit
  | ["--questions"] => DependencyAudit.questions
  | _ => throw (IO.userError "Expected no arguments or --questions")
