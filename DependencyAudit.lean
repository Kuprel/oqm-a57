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
  for (file,pages) in #[("Construction.tex",12),("A57.tex",6)] do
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
  let root := `A57.Statement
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
  unless modules == 34 do fail "Unexpected project module count"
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
