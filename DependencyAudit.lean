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
def verifyManuscripts (k : Kernel.Environment) (project : Array Name) : IO Unit := do
  let mut declared : Std.HashSet Name := {}
  for n in project do declared := declared.insert n
  let full := fun (s : String) =>
    if s.startsWith "A57." then s.toName else ("SpectralMixing." ++ s).toName
  for (file,pages) in #[("Structure.tex",32),("Construction.tex",12),("A57.tex",6)] do
    let paper ← IO.FS.readFile file
    let parts := paper.splitOn "\\newpage"
    unless parts.length == pages do fail s!"Page count changed in {file}"
    let mut count := 0
    let mut links := 0
    for part in parts, page in [1:pages+1] do
      let mut rows := 0
      for line in part.splitOn "\n" do
        unless line.startsWith "% proof " do continue
        let name::rest := (line.splitOn " ").drop 2 | fail s!"Missing theorem in {file}"
        let n := full name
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

def audit : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `A57.Structure
  let env ← importModules #[{module := root}] {} (trustLevel := 0) (loadExts := false)
  let k := env.toKernelEnv
  IO.println s!"Lean {Lean.versionString}"
  verifyFoundations k
  let mut roots := #[]
  let mut modes : Array Name := #[]
  let mut safe : Array Name := #[]
  let mut thmRoots : Array Name := #[]
  let mut modules := 0
  let mut theorems := 0
  for m in env.header.modules, md in env.header.moduleData do
    unless (`A57).isPrefixOf m.module || (`math).isPrefixOf m.module do continue
    modules := modules + 1
    unless md.constNames.size == md.constants.size do fail s!"Module size mismatch {m.module}"
    for n in md.constNames, ci in md.constants do
      unless n == ci.name do fail s!"Module name mismatch at {n}"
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
  unless modules == 116 do fail "Unexpected project module count"
  verifyManuscripts k roots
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
  let mustUse := #[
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

def main : IO Unit := DependencyAudit.audit
