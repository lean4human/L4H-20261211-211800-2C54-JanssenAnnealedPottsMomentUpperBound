import Target
import PottsAverage

open MeasureTheory

/-- The strict average excludes any positive root at or above the bound. -/
theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro q hq f moment orderParameter criticality hf hn hs hmass h4 _ _ t ht hzero
  have hmass' : (∫ w, f w) = 1 := by simpa [moment] using hmass
  obtain ⟨hp, c, hc, hlt⟩ := Potts.strict_average q t f hq ht hf hn hs hmass' h4
  let L := ∫ w : ℝ, Real.log ((Real.exp (t*w)+q-1)/q) * f w
  let J := ∫ w : ℝ, w * ((Real.exp (t*w)-1)/(Real.exp (t*w)+q-1)) * f w
  let M := ∫ w : ℝ, w * f w
  have hm : moment 1 = M := by simp only [moment, M, pow_one]
  change 0 < M at hp
  change L / moment 1 - (q-1)/(2*q)*t*(J / moment 1) - t/q = 0 at hzero
  rw [hm] at hzero
  have heq : L - (q-1)/(2*q)*t*J - t/q*M = 0 := by
    rw [← mul_div_assoc, ← sub_div] at hzero
    exact sub_eq_zero.mpr ((div_eq_iff hp.ne').mp (sub_eq_zero.mp hzero))
  change c * (t*M - 2*Real.log (q-1)) < L - (q-1)/(2*q)*t*J - t/q*M at hlt
  rw [heq] at hlt
  have hb : t*M < 2*Real.log (q-1) := by
    apply sub_neg.mp
    exact neg_of_mul_neg_right hlt hc.le
  rw [hmass, hm]
  calc
    t < (2*Real.log (q-1)) / M := (lt_div_iff₀ hp).mpr hb
    _ = _ := by ring
