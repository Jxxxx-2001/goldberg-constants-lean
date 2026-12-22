import Goldberg
import Lean

/-! Check the mathematical target independently of the proof and audit
its transitive local dependencies. A root import is not a proof dependency. -/
namespace Goldberg
open Barrier DefinitionReview

example : ∀ {f : ℂ → ℂ} {a b s : ℂ}, Data f {a,b} {s} → radius f = A₂ → a = b :=
  fun ht hm => Direct.coalescence ht hm

example :
    A₂ = μ₂ ∧ IsLeast {r : ℝ | ∃ f, F₂ f ∧ MaxRadius f r} μ₂ ∧
    (∃ U, PaperDirichlet U) ∧
    (∀ U, PaperDirichlet U → A₂ = Real.tan (Real.pi / 4 * (1 - U (Real.sqrt 2)))) ∧
    ∃ h, Canonical μ₂ h ∧ ∀ f, F₂ f ∧ MaxRadius f μ₂ ↔
      (∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → f z = h (u*z)) ∨
      (∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → 1 - f z = h (u*z)) := by
  simpa only [ExtremalForm,Rotated,Set.EqOn,mem_disk,swap,paperRadii] using main_theorem

/- Check the formula using only the hypotheses as printed in Theorem 1.1.
An arbitrary bound on the open domain suffices. -/
open InnerProductSpace in
example (U : ℂ → ℝ)
    (hc : ContinuousOn U {z : ℂ | z ≠ 0 ∧ 0 ≤ z.re ∧ z.re ≤ 2 ∧ z.re ≤ z.re^2 + z.im^2})
    (hh : HarmonicOnNhd U {z : ℂ | 0 < z.re ∧ z.re < 2 ∧ z.re < z.re^2 + z.im^2})
    (hb : ∃ M : ℝ, ∀ z : ℂ, 0 < z.re → z.re < 2 → z.re < z.re^2 + z.im^2 → |U z| ≤ M)
    (ha : ∀ z : ℂ, z ≠ 0 → z.re = 0 → U z = 0)
    (hr : ∀ z : ℂ, z.re = 2 → U z = 1)
    (hs : ∀ z : ℂ, z ≠ 0 → z.re^2 + z.im^2 = z.re → U z = 1) :
    A₂ = Real.tan (Real.pi / 4 * (1 - U (Real.sqrt 2))) := by
  obtain ⟨M,hM⟩ := hb
  exact main_theorem.2.2.2.1 U ⟨hc,hh,⟨M,fun z hz => hM z hz.1 hz.2.1 hz.2.2⟩,
    fun z hz => ha z hz.1,fun z _ => hr z,fun z hz => hs z hz.1⟩

open Real Set Outer Words

example {f : ℂ → ℂ} {hf : Exterior f} {u : Runs} (hu : Realizes hf u)
    (ht : (runMatrix u).trace = -14) (hd : DifferentiableOn ℂ f disk)
    {a : ℝ} {ls : List ℝ} (hs : (a :: ls).Pairwise (· ≤ ·))
    (he : ∀ t ∈ a :: ls, t ≤ a + 2*π)
    (hg : ∀ x y, a ≤ x → y ≤ a + 2*π → (∀ t ∈ ls, t ∉ Ioo x y) → Clear f x y) :
    2*π/(-log (innerRadius 7)) ≤ 2*π/(-log 0.0255) -
      3*Star.squares a (a+2*π) ls/(8*(-log 0.0255)^2) :=
  Star.star_energy hu ht hd hs he hg

example : OuterTrace := Star.outer_trace

open Set

example {f : ℂ → ℂ} :
    OneTwo f ↔ DifferentiableOn ℂ f disk ∧ Total f 0 1 ∧ Total f 1 2 :=
  oneTwo_iff

example {f : ℂ → ℂ} (hf : OneTwo f) :
    IsLeast (centeredRadius f '' disk) (leastRadius f) :=
  hf.least

example {f : ℂ → ℂ} (hf : OneTwo f) {w : ℂ} (hw : w ∈ disk) :
    IsGreatest ((fun z => ‖(z - w) / (1 - star w * z)‖) '' marked f) (centeredRadius f w) := by
  have he : (fun z => ‖(z - w) / (1 - star w * z)‖) = (fun z => delta w z) :=
    funext (center_norm_eq w)
  rw [he]
  exact hf.max_distance hw

example :
    IsLeast {r | ∃ f, OneTwo f ∧ hyperbolic (leastRadius f) = r}
      (2 * Real.artanh μ₂) ∧
    ∀ h, Canonical μ₂ h → ∀ f, OneTwo f ∧ hyperbolic (leastRadius f) = hyperbolic μ₂ ↔
      ∃ w ∈ disk, ∃ u : ℂ, ‖u‖ = 1 ∧
        EqOn f (fun z => 1 - h (u * ((z-w) / (1 - star w * z)))) disk :=
  corollary_2_1

example :
    IsLeast {r | ∃ f, RealSymmetric f ∧ OneTwo f ∧ hyperbolic (leastRadius f) = r}
      (hyperbolic μ₂) ∧
    ∀ h, Canonical μ₂ h → ∀ f, RealSymmetric f ∧ OneTwo f ∧ radius f = μ₂ ↔
      EqOn f (fun z => 1-h z) disk ∨ EqOn f (fun z => 1-h (-z)) disk :=
  corollary_2_2

example :
    BelgianChocolate.DiskFeasibleParameters = Ico tStar 1 ∧
    A₂ < Real.tan (Real.pi * BelgianChocolate.SlitHarmonicMeasure.lowerMass balancedSlit / 4) :=
  ⟨disk_threshold.1,corollary_2_3⟩

end Goldberg

#print axioms Goldberg.main_theorem
#print axioms Goldberg.Barrier.PaperDirichlet.unique_on_Q
#print axioms Goldberg.corollary_2_1
#print axioms Goldberg.corollary_2_2
#print axioms Goldberg.corollary_2_3
#print axioms Goldberg.Star.star_energy
#print axioms Goldberg.Star.no_fourteen
#print axioms Goldberg.Direct.coalescence

open Lean

private def project (m : Name) : Bool := (`Goldberg).isPrefixOf m

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for bad in [`Goldberg.penalty, `Goldberg.Minimizes, `Goldberg.no_descent,
      `Goldberg.Geometry.velocity, `Goldberg.Geometry.dDeltaSq, `Goldberg.Geometry.impossible,
      `Goldberg.split_impossible, `Goldberg.coalesce, `Goldberg.quantitative,
      `Goldberg.reduction, `Goldberg.Conclusion, `Goldberg.GoldbergConjecture,
      `Goldberg.A₂_harmonic_formula] do
    if env.contains bad then throwError "excluded declaration {bad}"
  for root in [`Goldberg.main_theorem, `Goldberg.corollary_2_1, `Goldberg.corollary_2_2,
      `Goldberg.corollary_2_3] do
    let mut work := [root]
    let mut seen : NameSet := {}
    let mut mods : NameSet := {}
    let mut n : Nat := 0
    let mut k : Nat := 0
    while !work.isEmpty do
      let name := work.head!
      work := work.tail!
      if seen.contains name then continue
      let some idx := env.getModuleIdxFor? name | continue
      let m := env.header.moduleNames[idx]!
      if !project m then continue
      if !mods.contains m then
        mods := mods.insert m
        k := k + 1
      seen := seen.insert name
      n := n + 1
      let some c := env.find? name | throwError "missing {name}"
      for dep in c.getUsedConstantsAsSet do
        work := dep :: work
    let required := if root == `Goldberg.main_theorem then
      [`Goldberg.Direct.main, `Goldberg.Direct.harmonic_formula,
      `Goldberg.Barrier.PaperDirichlet.unique_on_Q, `Goldberg.Barrier.DirichletData.toPaper,
      `Goldberg.Barrier.Q_exact, `Goldberg.Barrier.walls_exact, `Goldberg.Direct.attained, `Goldberg.radius_minimum_triple, `Goldberg.double_rigidity,
      `Goldberg.critical_point, `Goldberg.Surgery.localSurgery, `Goldberg.weights_three,
      `Goldberg.Star.no_fourteen, `Goldberg.Star.outer_trace, `Goldberg.Star.lower_length,
      `Goldberg.Star.star_energy, `Goldberg.Star.energy_limit, `Goldberg.Star.gap_energy, `Goldberg.Star.tent, `Goldberg.Star.rectangle,
      `Goldberg.Star.square_bound, `Goldberg.Star.cylinder, `Goldberg.Star.P_period,
      `Goldberg.Direct.no_descent, `Goldberg.Direct.balance, `Goldberg.Direct.antipodal,
      `Goldberg.Direct.error_bound, `Goldberg.Direct.coefficient, `Goldberg.Direct.obstruction,
      `Goldberg.Direct.coalescence, `Goldberg.Direct.value, `Goldberg.Direct.orbit]
    else if root == `Goldberg.corollary_2_1 then
      [`Goldberg.OneTwo.min_center, `Goldberg.Triple.changeCenter, `Goldberg.Direct.orbit,
       `Goldberg.optimal_center_iff]
    else if root == `Goldberg.corollary_2_2 then
      [`Goldberg.RealSymmetric.normalize, `Goldberg.Canonical.real, `Goldberg.optimal_center_iff, `Goldberg.Direct.orbit]
    else
      [`Goldberg.disk_threshold, `Goldberg.Direct.lower, `Goldberg.Direct.coalescence,
       `BelgianChocolate.SlitHarmonicMeasure.existsUnique_balanced_slit,
       `BelgianChocolate.SlitBoundaryGeometry.exists_candidate_of_balanced_slit,
       `BelgianChocolate.CandidateReflection.exists_marked_realization_of_comparisonCandidate,
       `BelgianChocolate.HarmonicComparison.disk_threshold_of_certified_witness]
    for req in required do
      unless seen.contains req do throwError "missing proof step {req} in {root}"
    if root != `Goldberg.corollary_2_3 then
      for m in mods do
        if (`Goldberg.Chocolate).isPrefixOf m then throwError "unexpected {m} in {root}"
    logInfo m!"PASS {root} ({k} local modules, {n} local declarations)"
  let mut count : Nat := 0
  let mut mods : Nat := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless project m do continue
    mods := mods + 1
    for c in md.constants do
      count := count + 1
      for ax in ← collectAxioms c.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {c.name}"
  unless mods == 321 do throwError "expected 321 local modules, got {mods}"
  logInfo m!"PASS axiom check ({mods} local modules, {count} declarations)"
