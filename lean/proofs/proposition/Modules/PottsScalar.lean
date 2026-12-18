import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Potts

noncomputable def G (q x : ℝ) : ℝ :=
  Real.log ((Real.exp x + q - 1) / q) -
    (q - 1) / (2 * q) * x * ((Real.exp x - 1) / (Real.exp x + q - 1)) - x / q

private noncomputable def ratio (q x : ℝ) : ℝ :=
  (Real.exp x - 1) / (Real.exp x + q - 1)

private noncomputable def rate (q x : ℝ) : ℝ :=
  q * Real.exp x / (Real.exp x + q - 1) ^ 2

private noncomputable def slopeG (q x : ℝ) : ℝ :=
  (q - 1) / (2 * q) * (ratio q x - x * rate q x)

private theorem ratio_deriv {q : ℝ} (hq : 2 < q) (x : ℝ) :
    HasDerivAt (ratio q) (rate q x) x := by
  have hp : 0 < Real.exp x + q - 1 := by linarith [Real.exp_pos x]
  have he := Real.hasDerivAt_exp x
  convert (he.sub_const 1).div ((he.add_const q).sub_const 1) hp.ne' using 1
  · rfl
  unfold rate
  ring

private theorem rate_deriv {q : ℝ} (hq : 2 < q) (x : ℝ) :
    HasDerivAt (rate q)
      (q * Real.exp x * (q - 1 - Real.exp x) / (Real.exp x + q - 1) ^ 3) x := by
  have hp : 0 < Real.exp x + q - 1 := by linarith [Real.exp_pos x]
  have he := Real.hasDerivAt_exp x
  convert (he.const_mul q).div (((he.add_const q).sub_const 1).pow 2)
    (pow_ne_zero 2 hp.ne') using 1
  · rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  field_simp
  ring

private theorem G_deriv {q : ℝ} (hq : 2 < q) (x : ℝ) :
    HasDerivAt (G q) (slopeG q x) x := by
  have hp : 0 < Real.exp x + q - 1 := by linarith [Real.exp_pos x]
  have hq' : 0 < q := by linarith
  have he := Real.hasDerivAt_exp x
  have hl := ((((he.add_const q).sub_const 1).div_const q).log (div_pos hp hq').ne')
  have hx := hasDerivAt_id' x
  convert (hl.sub ((hx.const_mul ((q - 1) / (2 * q))).mul (ratio_deriv hq x))).sub
    (hx.div_const q) using 1
  · rfl
  unfold slopeG ratio rate
  field_simp
  ring

private theorem slopeG_deriv {q : ℝ} (hq : 2 < q) (x : ℝ) :
    HasDerivAt (slopeG q)
      ((q - 1) / (2 * q) * x * (q * Real.exp x) / (Real.exp x + q - 1) ^ 3 *
        (Real.exp x - (q - 1))) x := by
  convert ((ratio_deriv hq x).sub ((hasDerivAt_id' x).mul (rate_deriv hq x))).const_mul
    ((q - 1) / (2 * q)) using 1
  · rfl
  ring

private theorem G_zero {q : ℝ} (hq : 2 < q) : G q 0 = 0 := by
  have hq' : q ≠ 0 := by linarith
  simp [G, show 1 + q - 1 = q by ring, hq']

private theorem G_root {q : ℝ} (hq : 2 < q) : G q (2 * Real.log (q - 1)) = 0 := by
  have hq' : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hden : (q - 1) ^ 2 + q - 1 = (q - 1) * q := by ring
  unfold G
  rw [two_mul, Real.exp_add, Real.exp_log hq1, ← sq, hden,
    mul_div_cancel_right₀ _ hq'.ne']
  field_simp
  ring

private theorem slopeG_left {q : ℝ} (hq : 2 < q) :
    StrictAntiOn (slopeG q) (Set.Icc 0 (Real.log (q - 1))) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x _ => (slopeG_deriv hq x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨hx, hx'⟩ := hx
  have hq' : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have he : Real.exp x < q - 1 := (Real.exp_lt_exp.mpr hx').trans_eq (Real.exp_log hq1)
  have hp : 0 < Real.exp x + q - 1 := by linarith [Real.exp_pos x]
  rw [(slopeG_deriv hq x).deriv]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr he)

private theorem slopeG_right {q : ℝ} (hq : 2 < q) :
    StrictMonoOn (slopeG q) (Set.Ici (Real.log (q - 1))) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ => (slopeG_deriv hq x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hq' : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hx' : 0 < x := (Real.log_pos (show 1 < q - 1 by linarith)).trans hx
  have he : q - 1 < Real.exp x := (Real.exp_log hq1).symm.trans_lt (Real.exp_lt_exp.mpr hx)
  have hp : 0 < Real.exp x + q - 1 := by linarith [Real.exp_pos x]
  rw [(slopeG_deriv hq x).deriv]
  exact mul_pos (by positivity) (sub_pos.mpr he)

private theorem slopeG_negative {q x : ℝ} (hq : 2 < q) (hx : 0 < x)
    (hx' : x ≤ Real.log (q - 1)) : slopeG q x < 0 := by
  have h := slopeG_left hq ⟨le_rfl, hx.le.trans hx'⟩ ⟨hx.le, hx'⟩ hx
  simpa [slopeG, ratio] using h

private theorem slopeG_positive {q : ℝ} (hq : 2 < q) :
    0 < slopeG q (2 * Real.log (q - 1)) := by
  have hl : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := exists_hasDerivAt_eq_zero (f := G q) (f' := slopeG q)
    (show 0 < 2 * Real.log (q - 1) by linarith)
    (fun x _ => (G_deriv hq x).continuousAt.continuousWithinAt)
    ((G_zero hq).trans (G_root hq).symm) (fun x _ => G_deriv hq x)
  have ht₁ : Real.log (q - 1) ≤ t := by
    by_contra! h
    exact (slopeG_negative hq ht h.le).ne he
  exact he.symm.trans_lt (slopeG_right hq ht₁ (ht₁.trans ht'.le) ht')

private theorem G_secant {q x y : ℝ} (hq : 2 < q) (h : x < y) :
    ∃ t ∈ Set.Ioo x y, slopeG q t * (y - x) = G q y - G q x := by
  obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope (G q) (slopeG q) h
    (fun w _ => (G_deriv hq w).continuousAt.continuousWithinAt) (fun w _ => G_deriv hq w)
  exact ⟨t, ht, (eq_div_iff (sub_pos.mpr h).ne').mp ht'⟩

/-- The tangent at the positive root lies strictly below the graph elsewhere
    on the nonnegative half-line. -/
theorem support (q : ℝ) (hq : 2 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → x ≠ 2 * Real.log (q - 1) →
      c * (x - 2 * Real.log (q - 1)) < G q x := by
  let z := 2 * Real.log (q - 1)
  have hz : Real.log (q - 1) ≤ z := by
    unfold z
    linarith [Real.log_pos (show 1 < q - 1 by linarith)]
  have hg : G q z = 0 := G_root hq
  have hc : 0 < slopeG q z := slopeG_positive hq
  refine ⟨slopeG q z, hc, ?_⟩
  intro x hx hxz
  change slopeG q z * (x - z) < G q x
  rcases lt_or_gt_of_ne hxz with h | h
  · obtain ⟨t, ⟨ht, ht'⟩, he⟩ := G_secant hq (show x < z from h)
    have hs : slopeG q t < slopeG q z := by
      rcases le_total t (Real.log (q - 1)) with hle | hle
      · exact (slopeG_negative hq (hx.trans_lt ht) hle).trans hc
      · exact slopeG_right hq hle hz ht'
    have hm := mul_lt_mul_of_pos_right hs (sub_pos.mpr (show x < z from h))
    rw [he, hg] at hm
    linarith
  · obtain ⟨t, ⟨ht, _⟩, he⟩ := G_secant hq (show z < x from h)
    have hs := slopeG_right hq hz (hz.trans ht.le) ht
    have hm := mul_lt_mul_of_pos_right hs (sub_pos.mpr (show z < x from h))
    rwa [he, hg, sub_zero] at hm

end Potts
