import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (q : ℝ), 2 < q → ∀ f : ℝ → ℝ,
    let moment : ℕ → ℝ := fun n =>
      MeasureTheory.integral MeasureTheory.volume (fun w : ℝ => w ^ n * f w)
    let orderParameter : ℝ → ℝ := fun t =>
      MeasureTheory.integral MeasureTheory.volume
        (fun w : ℝ => w * ((Real.exp (t * w) - 1) / (Real.exp (t * w) + q - 1)) * f w) /
        moment 1
    let criticality : ℝ → ℝ := fun t =>
      MeasureTheory.integral MeasureTheory.volume
        (fun w : ℝ => Real.log ((Real.exp (t * w) + q - 1) / q) * f w) /
        moment 1 - (q - 1) / (2 * q) * t * orderParameter t - t / q
    MeasureTheory.Integrable f →
    (∀ w : ℝ, 0 ≤ f w) →
    (∀ w : ℝ, w ≤ 0 → f w = 0) →
    moment 0 = 1 →
    MeasureTheory.Integrable (fun w : ℝ => w ^ (4 : ℕ) * f w) →
    (∃ s : ℝ, 0 < s ∧
      iteratedDeriv 2 orderParameter s = 0 ∧
      (∀ t : ℝ, 0 ≤ t → t < s → 0 < iteratedDeriv 2 orderParameter t) ∧
      (∀ t : ℝ, s < t → iteratedDeriv 2 orderParameter t < 0)) →
    (∃! t : ℝ, 0 < t ∧ criticality t = 0) →
    ∀ t : ℝ, 0 < t → criticality t = 0 →
      t < 2 * (moment 0 / moment 1) * Real.log (q - 1)
