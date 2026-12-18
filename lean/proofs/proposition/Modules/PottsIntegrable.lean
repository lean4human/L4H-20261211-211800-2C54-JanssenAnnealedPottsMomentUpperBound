import Mathlib

open MeasureTheory

namespace Potts

theorem integrable_parts (q t : ℝ) (f : ℝ → ℝ) (hq : 2 < q) (ht : 0 < t)
    (hf : Integrable f) (hn : ∀ w, 0 ≤ f w) (hs : ∀ w, w ≤ 0 → f w = 0)
    (h4 : Integrable (fun w : ℝ => w ^ (4 : ℕ) * f w)) :
    Integrable (fun w => w * f w) ∧
    Integrable (fun w => Real.log ((Real.exp (t*w)+q-1)/q) * f w) ∧
    Integrable (fun w => w * ((Real.exp (t*w)-1)/(Real.exp (t*w)+q-1)) * f w) := by
  have hq0 : 0 < q := by linarith
  have hlin : Integrable (fun w => w * f w) := by
    refine (hf.add h4).mono' (aestronglyMeasurable_id.mul hf.aestronglyMeasurable) ?_
    filter_upwards with w
    change ‖w * f w‖ ≤ f w + w ^ (4 : ℕ) * f w
    by_cases hw : w ≤ 0
    · simp [hs w hw]
    have hw0 : 0 ≤ w := le_of_not_ge hw
    have hb : w ≤ 1 + w ^ (4 : ℕ) := by
      rcases le_total w 1 with h | h
      · exact h.trans (le_add_of_nonneg_right (by positivity))
      · have hp : w ^ (1 : ℕ) ≤ w ^ (4 : ℕ) := pow_le_pow_right₀ h (by decide)
        rw [pow_one] at hp
        exact hp.trans (le_add_of_nonneg_left zero_le_one)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 (hn w))]
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hb (hn w)
  refine ⟨hlin, ?_, ?_⟩
  · have hm : Measurable (fun w : ℝ => Real.log ((Real.exp (t*w)+q-1)/q)) := by
      fun_prop
    refine (hlin.const_mul t).mono' (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards with w
    by_cases hw : w ≤ 0
    · simp [hs w hw]
    have he : 1 ≤ Real.exp (t*w) := Real.one_le_exp (mul_nonneg ht.le (le_of_not_ge hw))
    have hl : 1 ≤ (Real.exp (t*w)+q-1)/q := (le_div_iff₀ hq0).2 (by linarith)
    have hu : (Real.exp (t*w)+q-1)/q ≤ Real.exp (t*w) := by
      apply (div_le_iff₀ hq0).2
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ q-1 by linarith)]
    have hb := Real.log_le_log (zero_lt_one.trans_le hl) hu
    rw [Real.log_exp] at hb
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.log_nonneg hl) (hn w)),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (hn w)
  · have hm : Measurable (fun w : ℝ => w * ((Real.exp (t*w)-1)/(Real.exp (t*w)+q-1))) := by
      fun_prop
    refine hlin.mono' (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards with w
    by_cases hw : w ≤ 0
    · simp [hs w hw]
    have hw0 : 0 ≤ w := le_of_not_ge hw
    have he : 1 ≤ Real.exp (t*w) := Real.one_le_exp (mul_nonneg ht.le hw0)
    have hd : 0 < Real.exp (t*w)+q-1 := by linarith
    have hr := div_nonneg (sub_nonneg.mpr he) hd.le
    have hu : (Real.exp (t*w)-1)/(Real.exp (t*w)+q-1) ≤ 1 := by
      apply (div_le_iff₀ hd).2
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hw0 hr) (hn w))]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hw0 hu) (hn w)

end Potts
