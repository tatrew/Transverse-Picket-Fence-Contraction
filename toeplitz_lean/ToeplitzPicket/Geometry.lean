import ToeplitzPicket.Boss2Spiral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory

namespace ToeplitzPicket

local instance : Measure.IsAddHaarMeasure (volume : Measure Pt) := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

/-! ## Shared Geometric & Measure Helpers -/

/-- Reverse triangle inequality for the Euclidean norm on `ℝ²`. -/
lemma euclNorm_add_le (a b : Pt) : euclNorm (a + b) ≤ euclNorm a + euclNorm b := by
  have hsq : euclNorm (a + b) ^ 2 ≤ (euclNorm a + euclNorm b) ^ 2 := by
    rw [euclNorm_sq, add_sq, euclNorm_sq, euclNorm_sq]
    have hcs : a.1 * b.1 + a.2 * b.2 ≤ euclNorm a * euclNorm b := by
      have h1 : (a.1 * b.1 + a.2 * b.2) ^ 2 ≤ (a.1 ^ 2 + a.2 ^ 2) * (b.1 ^ 2 + b.2 ^ 2) := by
        nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]
      have h2 : (a.1 ^ 2 + a.2 ^ 2) * (b.1 ^ 2 + b.2 ^ 2) = (euclNorm a * euclNorm b) ^ 2 := by
        rw [mul_pow, euclNorm_sq, euclNorm_sq]
      rw [h2] at h1
      have hprod : 0 ≤ euclNorm a * euclNorm b :=
        mul_nonneg (euclNorm_nonneg a) (euclNorm_nonneg b)
      rcases le_or_gt (a.1 * b.1 + a.2 * b.2) (euclNorm a * euclNorm b) with hle | hgt
      · exact hle
      · exfalso; nlinarith
    simp only [Prod.fst_add, Prod.snd_add]
    linarith
  nlinarith [euclNorm_nonneg (a + b), euclNorm_nonneg a, euclNorm_nonneg b]

lemma abs_euclNorm_sub_le (a b : Pt) : |euclNorm a - euclNorm b| ≤ euclNorm (a - b) := by
  have h1 : euclNorm a ≤ euclNorm (a - b) + euclNorm b := by
    simpa [sub_add_cancel] using euclNorm_add_le (a - b) b
  have h2 : euclNorm b ≤ euclNorm (b - a) + euclNorm a := by
    simpa [sub_add_cancel] using euclNorm_add_le (b - a) a
  have hsym : euclNorm (b - a) = euclNorm (a - b) := by
    unfold euclNorm; simp only [Prod.fst_sub, Prod.snd_sub]; ring_nf
  rw [hsym] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Any continuous function `f : ℝ → ℝ` has a planar graph of 2D Lebesgue measure `0`. -/
lemma volume_graph_eq_zero {f : ℝ → ℝ} (hf : Continuous f) :
    volume { p : Pt | p.2 = f p.1 } = 0 := by
  have hclosed : IsClosed { p : Pt | p.2 = f p.1 } :=
    isClosed_eq continuous_snd (hf.comp continuous_fst)
  have hmeas : MeasurableSet { p : Pt | p.2 = f p.1 } := hclosed.measurableSet
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hmeas]
  have hfiber : ∀ x : ℝ, volume (Prod.mk x ⁻¹' { p : Pt | p.2 = f p.1 }) = 0 := by
    intro x
    have heq : Prod.mk x ⁻¹' { p : Pt | p.2 = f p.1 } = {f x} := by
      ext y; simp
    rw [heq, Real.volume_singleton]
  simp [hfiber]

/-- Unit-circle injectivity on `[0, 2π)`: `e_r θ₁ = e_r θ₂` implies `θ₁ = θ₂`. -/
lemma e_r_injOn_Ico : Set.InjOn e_r (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  have hcos : Real.cos θ₁ = Real.cos θ₂ := congrArg Prod.fst heq
  have hsin : Real.sin θ₁ = Real.sin θ₂ := congrArg Prod.snd heq
  by_cases hs : 0 ≤ Real.sin θ₁
  · have h₁_le : θ₁ ≤ Real.pi := by
      by_contra hgt
      push_neg at hgt
      have hneg := Real.sin_neg_of_neg_of_neg_pi_lt (x := θ₁ - 2 * Real.pi)
        (by linarith [h₁.2]) (by linarith)
      rw [Real.sin_sub_two_pi] at hneg
      linarith
    have h₂_le : θ₂ ≤ Real.pi := by
      by_contra hgt
      push_neg at hgt
      have hneg := Real.sin_neg_of_neg_of_neg_pi_lt (x := θ₂ - 2 * Real.pi)
        (by linarith [h₂.2]) (by linarith)
      rw [Real.sin_sub_two_pi] at hneg
      linarith
    exact Real.injOn_cos ⟨h₁.1, h₁_le⟩ ⟨h₂.1, h₂_le⟩ hcos
  · push_neg at hs
    have h₁_ge : Real.pi ≤ θ₁ := by
      by_contra hlt
      push_neg at hlt
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi h₁.1 (le_of_lt hlt)
      linarith
    have h₂_ge : Real.pi ≤ θ₂ := by
      by_contra hlt
      push_neg at hlt
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi h₂.1 (le_of_lt hlt)
      linarith
    have hcos' : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos]
    have hmem₁ : 2 * Real.pi - θ₁ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [h₁.2], by linarith⟩
    have hmem₂ : 2 * Real.pi - θ₂ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [h₂.2], by linarith⟩
    have hsub := Real.injOn_cos hmem₁ hmem₂ hcos'
    linarith

/-! ## Boss #1 Curve Geometry, Annulus Bound, Zero Area, and Infinite `p`-Variation -/

/-- Radial profile `r(θ) = 1 + ∑_{n=1}^∞ 3^{-(n+30)} cos(2^{(n+30)²} θ + n)` for Corollary 3.3. -/
noncomputable def boss1R (θ : ℝ) : ℝ := rLim 1 boss1A boss1W boss1Phase θ

/-- Warped Super-Weierstrass Jordan curve `γ(θ) = Φ_{B1}(r(θ) e_r(θ))` for Corollary 3.3. -/
noncomputable def boss1Gamma (θ : ℝ) : Pt := boss1Phi (boss1R θ • e_r θ)

lemma boss1A_summable_and_tsum :
    Summable (fun n : ℕ => boss1A (n + 1)) ∧
    ∑' n : ℕ, boss1A (n + 1) = (3 : ℝ)⁻¹ ^ 30 / 2 := by
  have hgeom : Summable (fun n : ℕ => ((3 : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have heq : (fun n : ℕ => boss1A (n + 1)) =
      (fun n : ℕ => ((3 : ℝ)⁻¹ ^ 31) * ((3 : ℝ)⁻¹) ^ n) := by
    funext n
    dsimp [boss1A]
    rw [show n + 1 + 30 = 31 + n by omega, pow_add]
  rw [heq]
  refine ⟨hgeom.mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

lemma boss1R_bounds (θ : ℝ) :
    |boss1R θ - 1| ≤ (3 : ℝ)⁻¹ ^ 30 / 2 ∧
    (3 / 4 : ℝ) ≤ boss1R θ ∧ boss1R θ ≤ 5 / 4 := by
  have ha := boss1A_summable_and_tsum
  have hterm : ∀ n : ℕ, ‖boss1A (n + 1) * Real.cos ((boss1W (n + 1) : ℝ) * θ + boss1Phase (n + 1))‖ ≤
      boss1A (n + 1) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by dsimp [boss1A]; positivity)]
    calc boss1A (n + 1) * |Real.cos ((boss1W (n + 1) : ℝ) * θ + boss1Phase (n + 1))|
        ≤ boss1A (n + 1) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by dsimp [boss1A]; positivity)
      _ = boss1A (n + 1) := mul_one _
  have habs : |boss1R θ - 1| ≤ (3 : ℝ)⁻¹ ^ 30 / 2 := by
    have hsub : boss1R θ - 1 = ∑' n : ℕ, boss1A (n + 1) * Real.cos ((boss1W (n + 1) : ℝ) * θ + boss1Phase (n + 1)) := by
      unfold boss1R rLim
      exact add_sub_cancel_left _ _
    rw [hsub, ← Real.norm_eq_abs, ← ha.2]
    have hfs : Summable (fun n : ℕ => boss1A (n + 1) * Real.cos ((boss1W (n + 1) : ℝ) * θ + boss1Phase (n + 1))) :=
      ha.1.of_norm_bounded hterm
    exact (norm_tsum_le_tsum_norm hfs.norm).trans (hfs.norm.tsum_le_tsum hterm ha.1)
  have hsmall : (3 : ℝ)⁻¹ ^ 30 / 2 ≤ 1 / 4 := by
    have h1 : ((3 : ℝ)⁻¹) ^ 30 ≤ ((3 : ℝ)⁻¹) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hbounds := abs_le.1 habs
  exact ⟨habs, by linarith, by linarith⟩

lemma continuous_boss1R : Continuous boss1R := by
  unfold boss1R rLim
  refine continuous_const.add ?_
  refine continuous_tsum (f := fun n θ => boss1A (n + 1) * Real.cos ((boss1W (n + 1) : ℝ) * θ + boss1Phase (n + 1)))
    (u := fun n => boss1A (n + 1)) ?_ boss1A_summable_and_tsum.1 ?_
  · intro n
    fun_prop
  · intro n θ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by dsimp [boss1A]; positivity)]
    calc boss1A (n + 1) * |Real.cos ((boss1W (n + 1) : ℝ) * θ + boss1Phase (n + 1))|
        ≤ boss1A (n + 1) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by dsimp [boss1A]; positivity)
      _ = boss1A (n + 1) := mul_one _

/-- **Corollary 3.3(1a) — Jordan curve parametrization without self-intersections:**
`boss1Gamma` is continuous, `2π`-periodic, and injective on `[0, 2π)`. -/
theorem boss1Gamma_jordan :
    Continuous boss1Gamma ∧
    Function.Periodic boss1Gamma (2 * Real.pi) ∧
    Set.InjOn boss1Gamma (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  have hcont_phi : Continuous boss1Phi := by
    unfold boss1Phi
    fun_prop
  have hcont_er : Continuous e_r := by
    unfold e_r
    fun_prop
  have hcont : Continuous boss1Gamma :=
    hcont_phi.comp (continuous_boss1R.smul hcont_er)
  have hper : Function.Periodic boss1Gamma (2 * Real.pi) := by
    intro θ
    have hr_per : boss1R (θ + 2 * Real.pi) = boss1R θ := by
      unfold boss1R rLim
      apply congrArg (1 + ·)
      refine tsum_congr (fun n => ?_)
      apply congrArg (boss1A (n + 1) * ·)
      have harg : (boss1W (n + 1) : ℝ) * (θ + 2 * Real.pi) + boss1Phase (n + 1) =
          ((boss1W (n + 1) : ℝ) * θ + boss1Phase (n + 1)) + (boss1W (n + 1) : ℕ) * (2 * Real.pi) := by
        ring
      rw [harg, Real.cos_add_nat_mul_two_pi]
    have her_per : e_r (θ + 2 * Real.pi) = e_r θ := by
      apply Prod.ext <;> simp [e_r, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp only [boss1Gamma, hr_per, her_per]
  have hinj : Set.InjOn boss1Gamma (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
    intro θ₁ h₁ θ₂ h₂ hEq
    have hpol : boss1R θ₁ • e_r θ₁ = boss1R θ₂ • e_r θ₂ := by
      have := congrArg boss1PhiInv hEq
      simpa only [boss1Gamma, boss1Phi_left_inv] using this
    have hr1 : 0 < boss1R θ₁ := lt_of_lt_of_le (by norm_num) (boss1R_bounds θ₁).2.1
    have hr2 : 0 < boss1R θ₂ := lt_of_lt_of_le (by norm_num) (boss1R_bounds θ₂).2.1
    have hnorm : boss1R θ₁ = boss1R θ₂ := by
      have h1 : euclNorm (boss1R θ₁ • e_r θ₁) = boss1R θ₁ := by
        rw [euclNorm_smul (le_of_lt hr1)]
        have her1 : euclNorm (e_r θ₁) = 1 := by
          unfold euclNorm e_r; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
        rw [her1, mul_one]
      have h2 : euclNorm (boss1R θ₂ • e_r θ₂) = boss1R θ₂ := by
        rw [euclNorm_smul (le_of_lt hr2)]
        have her2 : euclNorm (e_r θ₂) = 1 := by
          unfold euclNorm e_r; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
        rw [her2, mul_one]
      rw [← h1, ← h2, hpol]
    have her_eq : e_r θ₁ = e_r θ₂ := by
      rw [hnorm] at hpol
      exact smul_right_injective Pt (ne_of_gt hr2) hpol
    exact e_r_injOn_Ico h₁ h₂ her_eq
  exact ⟨hcont, hper, hinj⟩

private lemma boss1Gamma_dist_base (θ : ℝ) :
    euclNorm (boss1Gamma θ - boss1Phi (e_r θ)) ≤ 1 / 100 := by
  have hr := boss1R_bounds θ
  have hp1 : boss1R θ • e_r θ ∈ disk (5 / 4) := mem_disk_polar (by linarith) hr.2.2 θ
  have hp2 : e_r θ ∈ disk (5 / 4) := by
    simpa only [one_smul] using mem_disk_polar (by norm_num) (by norm_num : (1 : ℝ) ≤ 5 / 4) θ
  have hlip := norm_Phi_sub_le_on_disk hasFDerivAt_boss1Phi boss1DPhi_bounds_on_disk.1 hp1 hp2
  have hdiff : ‖boss1R θ • e_r θ - e_r θ‖ ≤ (3 : ℝ)⁻¹ ^ 30 / 2 := by
    have hsub : boss1R θ • e_r θ - e_r θ = (boss1R θ - 1) • e_r θ := by rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    calc |boss1R θ - 1| * ‖e_r θ‖ ≤ ((3 : ℝ)⁻¹ ^ 30 / 2) * 1 :=
          mul_le_mul hr.1 (norm_e_r_le θ) (norm_nonneg _) (by positivity)
      _ = (3 : ℝ)⁻¹ ^ 30 / 2 := mul_one _
  have hsmall : (2 : ℝ) * ((10 ^ 5 : ℝ) * ((3 : ℝ)⁻¹ ^ 30 / 2)) ≤ 1 / 100 := by norm_num
  calc euclNorm (boss1Gamma θ - boss1Phi (e_r θ))
      ≤ 2 * ‖boss1Phi (boss1R θ • e_r θ) - boss1Phi (e_r θ)‖ := euclNorm_le_two_mul_norm _
    _ ≤ 2 * ((10 ^ 5 : ℝ) * ‖boss1R θ • e_r θ - e_r θ‖) := by linarith
    _ ≤ 2 * ((10 ^ 5 : ℝ) * ((3 : ℝ)⁻¹ ^ 30 / 2)) := by gcongr
    _ ≤ 1 / 100 := hsmall

private lemma boss1Phi_34_snd :
    (boss1Phi (e_r (3 * Real.pi / 4))).2 = 11 / 4 + (5 / 2) * Real.sqrt 2 := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h34_er : e_r (3 * Real.pi / 4) = (-(Real.sqrt 2 / 2), Real.sqrt 2 / 2) := by
    have harg : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
    apply Prod.ext
    · change Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2)
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four]
    · change Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2
      rw [harg, Real.sin_pi_sub, Real.sin_pi_div_four]
  rw [h34_er]
  dsimp [boss1Phi]
  have h4 : (Real.sqrt 2) ^ 4 = 4 := by
    calc (Real.sqrt 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [hs2_sq]
      _ = 4 := by norm_num
  have h3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
    calc (Real.sqrt 2) ^ 3 = (Real.sqrt 2 ^ 2) * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hs2_sq]
  have hpoly :
      Real.sqrt 2 / 2 +
          ((-(Real.sqrt 2 / 2) + 4 * ((Real.sqrt 2 / 2) ^ 4 - (Real.sqrt 2 / 2) ^ 2)) ^ 4 -
            (-(Real.sqrt 2 / 2) + 4 * ((Real.sqrt 2 / 2) ^ 4 - (Real.sqrt 2 / 2) ^ 2)) ^ 2) =
      Real.sqrt 2 / 2 +
          ((Real.sqrt 2 / 2) ^ 4 * 1 + 4 * (Real.sqrt 2 / 2) ^ 3 + 5 * (Real.sqrt 2 / 2) ^ 2 +
            2 * (Real.sqrt 2 / 2) + 0) := by
    have hy : (Real.sqrt 2 / 2) ^ 4 - (Real.sqrt 2 / 2) ^ 2 = -(1 / 4 : ℝ) := by
      calc (Real.sqrt 2 / 2) ^ 4 - (Real.sqrt 2 / 2) ^ 2
          = (Real.sqrt 2) ^ 4 / 16 - (Real.sqrt 2) ^ 2 / 4 := by ring
        _ = 4 / 16 - 2 / 4 := by rw [h4, hs2_sq]
        _ = -(1 / 4 : ℝ) := by norm_num
    rw [hy]
    ring
  rw [hpoly]
  calc Real.sqrt 2 / 2 +
          ((Real.sqrt 2 / 2) ^ 4 * 1 + 4 * (Real.sqrt 2 / 2) ^ 3 + 5 * (Real.sqrt 2 / 2) ^ 2 +
            2 * (Real.sqrt 2 / 2) + 0)
      = (Real.sqrt 2) ^ 4 / 16 + (Real.sqrt 2) ^ 3 / 2 + 5 * (Real.sqrt 2) ^ 2 / 4 + 3 * Real.sqrt 2 / 2 := by ring
    _ = 4 / 16 + (2 * Real.sqrt 2) / 2 + 5 * 2 / 4 + 3 * Real.sqrt 2 / 2 := by rw [h4, h3, hs2_sq]
    _ = 11 / 4 + 5 / 2 * Real.sqrt 2 := by ring

/-- **Corollary 3.3(1b) — Outside Matschke's `1 + √2` origin-centered annulus bound:**
`‖γ(3π/4)‖₂ > (1 + √2) ‖γ(0)‖₂`. -/
theorem boss1Gamma_outside_matschke :
    (1 + Real.sqrt 2) * euclNorm (boss1Gamma 0) < euclNorm (boss1Gamma (3 * Real.pi / 4)) := by
  have h0_val : boss1Phi (e_r 0) = (1, 0) := by
    apply Prod.ext <;> simp [boss1Phi, e_r]
  have h0_eucl : euclNorm (boss1Gamma 0) ≤ 101 / 100 := by
    have htri := abs_euclNorm_sub_le (boss1Gamma 0) (boss1Phi (e_r 0))
    have hbase : euclNorm (boss1Phi (e_r 0)) = 1 := by
      rw [h0_val]; unfold euclNorm; norm_num
    have h1 := (abs_le.1 htri).2
    have h2 := boss1Gamma_dist_base 0
    linarith
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2_lo : (14 / 10 : ℝ) < Real.sqrt 2 := by nlinarith
  have hs2_hi : Real.sqrt 2 < 15 / 10 := by nlinarith
  have h34_base : (25 / 4 : ℝ) < euclNorm (boss1Phi (e_r (3 * Real.pi / 4))) := by
    have hle : |(boss1Phi (e_r (3 * Real.pi / 4))).2| ≤ euclNorm (boss1Phi (e_r (3 * Real.pi / 4))) :=
      (abs_snd_le_norm _).trans (norm_le_euclNorm _)
    have hsnd_gt : (25 / 4 : ℝ) < (boss1Phi (e_r (3 * Real.pi / 4))).2 := by rw [boss1Phi_34_snd]; linarith
    have habs : (boss1Phi (e_r (3 * Real.pi / 4))).2 ≤ |(boss1Phi (e_r (3 * Real.pi / 4))).2| := le_abs_self _
    linarith
  have h34_eucl : (6 : ℝ) < euclNorm (boss1Gamma (3 * Real.pi / 4)) := by
    have htri := abs_euclNorm_sub_le (boss1Gamma (3 * Real.pi / 4)) (boss1Phi (e_r (3 * Real.pi / 4)))
    have h1 := (abs_le.1 htri).1
    have h2 := boss1Gamma_dist_base (3 * Real.pi / 4)
    linarith
  have hprod : (1 + Real.sqrt 2) * euclNorm (boss1Gamma 0) < 6 := by
    have hnn := euclNorm_nonneg (boss1Gamma 0)
    nlinarith
  linarith

/-- **Corollary 3.3(1b) — Exact `> 6.5` origin-centered annulus ratio:**
`‖γ(3π/4)‖₂ > 6.5 ‖γ(0)‖₂` (matching the explicit numerical ratio claimed in the proof). -/
theorem boss1Gamma_outside_matschke_ratio65 :
    (65 / 10 : ℝ) * euclNorm (boss1Gamma 0) < euclNorm (boss1Gamma (3 * Real.pi / 4)) := by
  have hdist_tight : ∀ θ : ℝ, euclNorm (boss1Gamma θ - boss1Phi (e_r θ)) ≤ 1 / 10000 := by
    intro θ
    have hr := boss1R_bounds θ
    have hp1 : boss1R θ • e_r θ ∈ disk (5 / 4) := mem_disk_polar (by linarith) hr.2.2 θ
    have hp2 : e_r θ ∈ disk (5 / 4) := by
      simpa only [one_smul] using mem_disk_polar (by norm_num) (by norm_num : (1 : ℝ) ≤ 5 / 4) θ
    have hlip := norm_Phi_sub_le_on_disk hasFDerivAt_boss1Phi boss1DPhi_bounds_on_disk.1 hp1 hp2
    have hdiff : ‖boss1R θ • e_r θ - e_r θ‖ ≤ (3 : ℝ)⁻¹ ^ 30 / 2 := by
      have hsub : boss1R θ • e_r θ - e_r θ = (boss1R θ - 1) • e_r θ := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      calc |boss1R θ - 1| * ‖e_r θ‖ ≤ ((3 : ℝ)⁻¹ ^ 30 / 2) * 1 :=
            mul_le_mul hr.1 (norm_e_r_le θ) (norm_nonneg _) (by positivity)
        _ = (3 : ℝ)⁻¹ ^ 30 / 2 := mul_one _
    have hsmall : (2 : ℝ) * ((10 ^ 5 : ℝ) * ((3 : ℝ)⁻¹ ^ 30 / 2)) ≤ 1 / 10000 := by norm_num
    calc euclNorm (boss1Gamma θ - boss1Phi (e_r θ))
        ≤ 2 * ‖boss1Phi (boss1R θ • e_r θ) - boss1Phi (e_r θ)‖ := euclNorm_le_two_mul_norm _
      _ ≤ 2 * ((10 ^ 5 : ℝ) * ‖boss1R θ • e_r θ - e_r θ‖) := by linarith
      _ ≤ 2 * ((10 ^ 5 : ℝ) * ((3 : ℝ)⁻¹ ^ 30 / 2)) := by gcongr
      _ ≤ 1 / 10000 := hsmall
  have h0_val : boss1Phi (e_r 0) = (1, 0) := by
    apply Prod.ext <;> simp [boss1Phi, e_r]
  have h0_eucl : euclNorm (boss1Gamma 0) ≤ 10001 / 10000 := by
    have htri := abs_euclNorm_sub_le (boss1Gamma 0) (boss1Phi (e_r 0))
    have hbase : euclNorm (boss1Phi (e_r 0)) = 1 := by
      rw [h0_val]; unfold euclNorm; norm_num
    have h1 := (abs_le.1 htri).2
    have h2 := hdist_tight 0
    linarith
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by nlinarith
  have h34_fst : (boss1Phi (e_r (3 * Real.pi / 4))).1 = -1 - Real.sqrt 2 / 2 := by
    have h34_er : e_r (3 * Real.pi / 4) = (-(Real.sqrt 2 / 2), Real.sqrt 2 / 2) := by
      have harg : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
      apply Prod.ext
      · change Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2)
        rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four]
      · change Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2
        rw [harg, Real.sin_pi_sub, Real.sin_pi_div_four]
    rw [h34_er]
    dsimp [boss1Phi]
    have h4 : (Real.sqrt 2) ^ 4 = 4 := by
      calc (Real.sqrt 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [hs2_sq]
        _ = 4 := by norm_num
    calc -(Real.sqrt 2 / 2) + 4 * ((Real.sqrt 2 / 2) ^ 4 - (Real.sqrt 2 / 2) ^ 2)
        = -(Real.sqrt 2 / 2) + (Real.sqrt 2) ^ 4 / 4 - (Real.sqrt 2) ^ 2 := by ring
      _ = -(Real.sqrt 2 / 2) + 4 / 4 - 2 := by rw [h4, hs2_sq]
      _ = -1 - Real.sqrt 2 / 2 := by ring
  have h34_base : (651 / 100 : ℝ) < euclNorm (boss1Phi (e_r (3 * Real.pi / 4))) := by
    have hsq : (651 / 100 : ℝ) ^ 2 < euclNorm (boss1Phi (e_r (3 * Real.pi / 4))) ^ 2 := by
      rw [euclNorm_sq, h34_fst, boss1Phi_34_snd]
      nlinarith
    have hnn := euclNorm_nonneg (boss1Phi (e_r (3 * Real.pi / 4)))
    nlinarith
  have h34_eucl : (6509 / 1000 : ℝ) < euclNorm (boss1Gamma (3 * Real.pi / 4)) := by
    have htri := abs_euclNorm_sub_le (boss1Gamma (3 * Real.pi / 4)) (boss1Phi (e_r (3 * Real.pi / 4)))
    have h1 := (abs_le.1 htri).1
    have h2 := hdist_tight (3 * Real.pi / 4)
    linarith
  linarith

/-- Exact bounded interior of the warped polar Jordan curve `boss1Gamma` under the global
homeomorphism `boss1Phi`: the image of `{p | p = 0 ∨ ‖p‖₂ < boss1R (argPt p)}`. -/
def boss1Interior : Set Pt :=
  { c : Pt | let p := boss1PhiInv c; p = 0 ∨ euclNorm p < boss1R (argPt p) }

private noncomputable def unitComplex (p : Pt) : ℂ :=
  ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / (euclNorm p : ℂ)

private noncomputable def boss1RExt (p : Pt) : ℝ :=
  1 + ∑' n : ℕ, boss1A (n + 1) *
    (Complex.exp ((boss1Phase (n + 1) : ℂ) * Complex.I) *
      (unitComplex p) ^ (boss1W (n + 1))).re

private lemma norm_unitComplex {p : Pt} (hp : p ≠ 0) : ‖unitComplex p‖ = 1 := by
  have hpos : 0 < euclNorm p := euclNorm_pos_of_ne_zero hp
  have hnum : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ = euclNorm p := by
    have hsq : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ^ 2 = euclNorm p ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, euclNorm_sq]
      simp [sq]
    nlinarith [norm_nonneg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), euclNorm_nonneg p]
  unfold unitComplex
  rw [norm_div, hnum, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self (ne_of_gt hpos)]

private lemma boss1RExt_eq_boss1R {p : Pt} (hp : p ≠ 0) :
    boss1RExt p = boss1R (argPt p) := by
  have hpos : 0 < euclNorm p := euclNorm_pos_of_ne_zero hp
  set θ := argPt p
  have hpol : p = euclNorm p • e_r θ := (polar_repr hp).symm
  have hp1 : p.1 = euclNorm p * Real.cos θ := by simpa [e_r] using congrArg Prod.fst hpol
  have hp2 : p.2 = euclNorm p * Real.sin θ := by simpa [e_r] using congrArg Prod.snd hpol
  have hunit : unitComplex p = Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold unitComplex
    rw [hp1, hp2]
    have hnz : (euclNorm p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hpos)
    have hfac : (((euclNorm p * Real.cos θ : ℝ) : ℂ) +
        ((euclNorm p * Real.sin θ : ℝ) : ℂ) * Complex.I) =
        (euclNorm p : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hfac, mul_div_cancel_left₀ _ hnz, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  unfold boss1RExt boss1R rLim
  apply congrArg (1 + ·)
  refine tsum_congr (fun n => ?_)
  apply congrArg (boss1A (n + 1) * ·)
  rw [hunit]
  set k : ℕ := boss1W (n + 1)
  have hpow : (Complex.exp ((θ : ℂ) * Complex.I)) ^ k =
      Complex.exp (((k : ℝ) * θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_natCast_mul]
    apply congrArg Complex.exp
    push_cast; ring
  rw [hpow, ← Complex.exp_add]
  have harg : (boss1Phase (n + 1) : ℂ) * Complex.I + ((k : ℝ) * θ : ℂ) * Complex.I =
      ((((k : ℝ) * θ + boss1Phase (n + 1) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma continuousOn_boss1RExt : ContinuousOn boss1RExt {p : Pt | p ≠ 0} := by
  have hcont_eucl : Continuous euclNorm := by
    unfold euclNorm; fun_prop
  have hcont_unit : ContinuousOn unitComplex {p : Pt | p ≠ 0} := by
    unfold unitComplex
    refine ContinuousOn.div ?_ ?_ (fun p hp => Complex.ofReal_ne_zero.2 (ne_of_gt (euclNorm_pos_of_ne_zero hp)))
    · exact ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
    · exact (Complex.continuous_ofReal.comp hcont_eucl).continuousOn
  unfold boss1RExt
  refine continuousOn_const.add ?_
  refine continuousOn_tsum (u := fun n => boss1A (n + 1)) ?_ boss1A_summable_and_tsum.1 ?_
  · intro n
    have hpow : ContinuousOn (fun p : Pt => (unitComplex p) ^ (boss1W (n + 1))) {p : Pt | p ≠ 0} :=
      hcont_unit.pow _
    have hmul : ContinuousOn (fun p : Pt =>
        Complex.exp ((boss1Phase (n + 1) : ℂ) * Complex.I) * (unitComplex p) ^ (boss1W (n + 1)))
        {p : Pt | p ≠ 0} := continuousOn_const.mul hpow
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hmul)
  · intro n p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by dsimp only [boss1A]; positivity)]
    have hre_le : |(Complex.exp ((boss1Phase (n + 1) : ℂ) * Complex.I) *
        (unitComplex p) ^ (boss1W (n + 1))).re| ≤ 1 := by
      have h1 := Complex.abs_re_le_norm (Complex.exp ((boss1Phase (n + 1) : ℂ) * Complex.I) *
        (unitComplex p) ^ (boss1W (n + 1)))
      have h2 : ‖Complex.exp ((boss1Phase (n + 1) : ℂ) * Complex.I) *
          (unitComplex p) ^ (boss1W (n + 1))‖ = 1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, norm_unitComplex hp, one_pow]
      linarith
    calc boss1A (n + 1) * |(Complex.exp ((boss1Phase (n + 1) : ℂ) * Complex.I) *
            (unitComplex p) ^ (boss1W (n + 1))).re|
        ≤ boss1A (n + 1) * 1 := mul_le_mul_of_nonneg_left hre_le (by dsimp only [boss1A]; positivity)
      _ = boss1A (n + 1) := mul_one _

/-- **Corollary 3.3(1b) strengthened — Outside Matschke's `1 + √2` annulus bound for EVERY
interior center `c ∈ boss1Interior`:**
For every center `c` in the bounded interior of `boss1Gamma`, there exist `θ₁, θ₂` with
`(1 + √2) ‖γ(θ₁) - c‖₂ < ‖γ(θ₂) - c‖₂` (in fact the ratio exceeds `3.56 > 1 + √2`). -/
theorem boss1Gamma_outside_matschke_all_centers :
    ∀ c ∈ boss1Interior, ∃ θ₁ θ₂ : ℝ,
      (1 + Real.sqrt 2) * euclNorm (boss1Gamma θ₁ - c) < euclNorm (boss1Gamma θ₂ - c) := by
  intro c hc
  set p₀ : Pt := boss1PhiInv c
  have hp₀_phi : boss1Phi p₀ = c := boss1Phi_right_inv c
  set u₀ : ℝ := c.1
  set y₀ : ℝ := p₀.2
  have hc_eq : c = (u₀, y₀ + (u₀ ^ 4 - u₀ ^ 2)) := by
    have h1 : p₀.1 + 4 * (p₀.2 ^ 4 - p₀.2 ^ 2) = u₀ := by
      have := congrArg Prod.fst hp₀_phi
      simpa only [boss1Phi, u₀] using this
    have h2 : p₀.2 + (u₀ ^ 4 - u₀ ^ 2) = c.2 := by
      have := congrArg Prod.snd hp₀_phi
      dsimp only [boss1Phi] at this
      rw [h1] at this
      exact this
    apply Prod.ext
    · rfl
    · exact h2.symm
  have hp₀_eq : p₀ = (u₀ - 4 * (y₀ ^ 4 - y₀ ^ 2), y₀) := by
    have h1 : p₀.1 + 4 * (p₀.2 ^ 4 - p₀.2 ^ 2) = u₀ := by
      have := congrArg Prod.fst hp₀_phi
      simpa only [boss1Phi, u₀] using this
    apply Prod.ext
    · dsimp only [y₀]; linarith
    · rfl
  -- Tight upper bound `boss1R θ ≤ 1001 / 1000 < 101 / 100`.
  have hR_le_1001 : ∀ θ : ℝ, boss1R θ ≤ 1001 / 1000 := by
    intro θ
    have h1 := (abs_le.1 (boss1R_bounds θ).1).2
    have h2 : (3 : ℝ)⁻¹ ^ 30 / 2 ≤ 1 / 1000 := by norm_num
    linarith
  have hp₀_norm : euclNorm p₀ < 101 / 100 := by
    rcases hc with h0 | hlt
    · dsimp only [p₀]; rw [h0]; unfold euclNorm; norm_num
    · linarith [hR_le_1001 (argPt p₀)]
  have hy₀_abs : |y₀| < 101 / 100 := by
    have hle : |y₀| ≤ euclNorm p₀ := (abs_snd_le_norm p₀).trans (norm_le_euclNorm p₀)
    linarith
  -- Move vertically in `(u, v)` along `u = u₀` to `y_end = ±101/100` (distance `≤ 101/100`).
  set y_end : ℝ := if 0 ≤ y₀ then 101 / 100 else -(101 / 100)
  have hy_end_abs : |y_end| = 101 / 100 := by
    dsimp only [y_end]
    split_ifs <;> norm_num
  have hdist_end : |y_end - y₀| ≤ 101 / 100 := by
    dsimp only [y_end]
    split_ifs with h
    · rw [abs_of_nonneg (by linarith [(abs_le.1 (le_of_lt hy₀_abs)).2])]; linarith
    · have hlt0 : y₀ < 0 := lt_of_not_ge h
      rw [abs_of_nonpos (by linarith [(abs_le.1 (le_of_lt hy₀_abs)).1])]; linarith
  let yPath : ℝ → ℝ := fun t => y₀ + t * (y_end - y₀)
  let β : ℝ → Pt := fun t => (u₀ - 4 * ((yPath t) ^ 4 - (yPath t) ^ 2), yPath t)
  have hβ_cont : Continuous β := by
    dsimp only [β, yPath]; fun_prop
  have hβ_norm_cont : Continuous (fun t => euclNorm (β t)) := by
    have : Continuous euclNorm := by unfold euclNorm; fun_prop
    exact this.comp hβ_cont
  have hβ0 : β 0 = p₀ := by
    dsimp only [β, yPath]; simp only [zero_mul, add_zero]; exact hp₀_eq.symm
  have hβ1_norm : (101 / 100 : ℝ) ≤ euclNorm (β 1) := by
    have hy1 : (β 1).2 = y_end := by dsimp only [β, yPath]; ring
    have hle : |(β 1).2| ≤ euclNorm (β 1) := (abs_snd_le_norm (β 1)).trans (norm_le_euclNorm (β 1))
    rw [hy1, hy_end_abs] at hle
    exact hle
  have hβ1_nz : β 1 ≠ 0 := by
    intro h0; rw [h0] at hβ1_norm; unfold euclNorm at hβ1_norm; norm_num at hβ1_norm
  -- Find `t_start ∈ [0, 1]` such that `β` avoids `0` on `[t_start, 1]` and starts inside `boss1R`.
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ { t : ℝ | euclNorm (β t) ≤ 1 / 2 }
  have ht_start_ex : ∃ t_start ∈ Set.Icc (0 : ℝ) 1,
      (∀ t ∈ Set.Icc t_start 1, β t ≠ 0) ∧
      euclNorm (β t_start) ≤ boss1RExt (β t_start) := by
    by_cases hSne : S.Nonempty
    · have hS_comp : IsCompact S :=
        isCompact_Icc.inter_right (isClosed_le hβ_norm_cont continuous_const)
      obtain ⟨t_s, htS, hmax⟩ := hS_comp.exists_isMaxOn hSne continuous_id.continuousOn
      have hts_lt1 : t_s < 1 := by
        rcases eq_or_lt_of_le htS.1.2 with rfl | hlt
        · exfalso; have h12 : euclNorm (β 1) ≤ 1 / 2 := htS.2; linarith
        · exact hlt
      have hts_eq : euclNorm (β t_s) = 1 / 2 := by
        have hle : euclNorm (β t_s) ≤ 1 / 2 := htS.2
        by_contra hne
        have hlt : euclNorm (β t_s) < 1 / 2 := lt_of_le_of_ne hle hne
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hβ_norm_cont.continuousAt (1 / 2 - euclNorm (β t_s)) (by linarith)
        set t' : ℝ := min 1 (t_s + δ / 2)
        have ht'_gt : t_s < t' := lt_min hts_lt1 (by linarith)
        have ht'_mem : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans htS.1.1 (le_of_lt ht'_gt), min_le_left _ _⟩
        have hdist : dist t' t_s < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have : t' ≤ t_s + δ / 2 := min_le_right _ _
          linarith
        have hval := hδ hdist
        rw [Real.dist_eq] at hval
        have ht'_le : euclNorm (β t') ≤ 1 / 2 := by linarith [(abs_lt.1 hval).2]
        have hle_max : t' ≤ t_s := hmax ⟨ht'_mem, ht'_le⟩
        linarith
      refine ⟨t_s, htS.1, fun t ht => ?_, ?_⟩
      · intro h0
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · rw [h0] at hts_eq; unfold euclNorm at hts_eq; norm_num at hts_eq
        · have ht_not_S : t ∉ S := fun hmem => not_lt_of_ge (hmax hmem) hgt
          have hmem_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans htS.1.1 ht.1, ht.2⟩
          have hgt_half : 1 / 2 < euclNorm (β t) := by
            by_contra hle
            exact ht_not_S ⟨hmem_Icc, le_of_not_gt hle⟩
          rw [h0] at hgt_half; unfold euclNorm at hgt_half; norm_num at hgt_half
      · have hts_nz : β t_s ≠ 0 := by
          intro h0; rw [h0] at hts_eq; unfold euclNorm at hts_eq; norm_num at hts_eq
        rw [boss1RExt_eq_boss1R hts_nz, hts_eq]
        linarith [(boss1R_bounds (argPt (β t_s))).2.1]
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, fun t ht => ?_, ?_⟩
      · intro h0
        have hmem : t ∈ S := ⟨ht, show euclNorm (β t) ≤ 1 / 2 by rw [h0]; unfold euclNorm; norm_num⟩
        exact hSne ⟨t, hmem⟩
      · have h0_nz : β 0 ≠ 0 := by
          intro h0
          exact hSne ⟨0, ⟨⟨le_rfl, by norm_num⟩, show euclNorm (β 0) ≤ 1 / 2 by rw [h0]; unfold euclNorm; norm_num⟩⟩
        rw [boss1RExt_eq_boss1R h0_nz, hβ0]
        rcases hc with hp0 | hlt
        · exfalso; exact h0_nz (hβ0.trans hp0)
        · exact le_of_lt hlt
  obtain ⟨t_start, ht_start_mem, hβ_nz_on, hf_start⟩ := ht_start_ex
  -- Apply 1D IVT to `f t = euclNorm (β t) - boss1RExt (β t)` on `[t_start, 1]`.
  let f : ℝ → ℝ := fun t => euclNorm (β t) - boss1RExt (β t)
  have hf_cont : ContinuousOn f (Set.Icc t_start 1) :=
    hβ_norm_cont.continuousOn.sub (continuousOn_boss1RExt.comp hβ_cont.continuousOn (fun t ht => hβ_nz_on t ht))
  have hf_le0 : f t_start ≤ 0 := by dsimp only [f]; linarith
  have hf_ge0 : 0 ≤ f 1 := by
    dsimp only [f]
    rw [boss1RExt_eq_boss1R hβ1_nz]
    linarith [hR_le_1001 (argPt (β 1))]
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (f t_start) (f 1) := ⟨hf_le0, hf_ge0⟩
  obtain ⟨t_star, ht_star_mem, hf_zero⟩ := intermediate_value_Icc ht_start_mem.2 hf_cont hzero_mem
  have hβs_nz : β t_star ≠ 0 := hβ_nz_on t_star ht_star_mem
  set θ₁ : ℝ := argPt (β t_star)
  have hβs_norm : euclNorm (β t_star) = boss1R θ₁ := by
    have h1 : euclNorm (β t_star) = boss1RExt (β t_star) := by dsimp only [f] at hf_zero; linarith
    rwa [boss1RExt_eq_boss1R hβs_nz] at h1
  have hβs_pol : β t_star = boss1R θ₁ • e_r θ₁ := by
    rw [← hβs_norm]; exact (polar_repr hβs_nz).symm
  have hγ1 : boss1Gamma θ₁ = (u₀, yPath t_star + (u₀ ^ 4 - u₀ ^ 2)) := by
    unfold boss1Gamma
    rw [← hβs_pol]
    apply Prod.ext
    · dsimp only [boss1Phi, β]; ring
    · dsimp only [boss1Phi, β]
      have hu : (u₀ - 4 * (yPath t_star ^ 4 - yPath t_star ^ 2)) +
          4 * (yPath t_star ^ 4 - yPath t_star ^ 2) = u₀ := by ring
      rw [hu]
  have hd1_le : euclNorm (boss1Gamma θ₁ - c) ≤ 101 / 100 := by
    have ht_star_01 : t_star ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht_start_mem.1 ht_star_mem.1, ht_star_mem.2⟩
    have hsub : boss1Gamma θ₁ - c = (0, yPath t_star - y₀) := by
      rw [hγ1, hc_eq]; apply Prod.ext <;> simp
    rw [hsub]
    unfold euclNorm
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs]
    have hy_diff : yPath t_star - y₀ = t_star * (y_end - y₀) := by dsimp only [yPath]; ring
    rw [hy_diff, abs_mul, abs_of_nonneg ht_star_01.1]
    calc t_star * |y_end - y₀| ≤ 1 * (101 / 100 : ℝ) :=
          mul_le_mul ht_star_01.2 hdist_end (abs_nonneg _) zero_le_one
      _ = 101 / 100 := one_mul _
  -- Lower bound `max (‖γ(3π/4) - c‖₂, ‖γ(3π/2) - c‖₂) ≥ 36 / 10` via triangle inequality.
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2_lo : (14 / 10 : ℝ) < Real.sqrt 2 := by nlinarith
  have hs2_hi : Real.sqrt 2 < 15 / 10 := by nlinarith
  have h32_base : boss1Phi (e_r (3 * Real.pi / 2)) = (0, -1) := by
    have h3 : (3 * Real.pi / 2 : ℝ) = boss1Theta0 3 := rfl
    rw [h3, boss1_er_theta0 3]
    apply Prod.ext <;> simp [boss1Phi] <;> norm_num
  have h34_snd_gt : (25 / 4 : ℝ) - 1 / 100 < (boss1Gamma (3 * Real.pi / 4)).2 := by
    have h1 : |(boss1Gamma (3 * Real.pi / 4)).2 - (boss1Phi (e_r (3 * Real.pi / 4))).2| ≤ 1 / 100 := by
      have h := (abs_snd_le_norm (boss1Gamma (3 * Real.pi / 4) - boss1Phi (e_r (3 * Real.pi / 4)))).trans
        (norm_le_euclNorm _)
      exact h.trans (boss1Gamma_dist_base (3 * Real.pi / 4))
    have h2 := (abs_le.1 h1).1
    rw [boss1Phi_34_snd] at h2
    linarith
  have h32_snd_lt : (boss1Gamma (3 * Real.pi / 2)).2 ≤ -1 + 1 / 100 := by
    have h1 : |(boss1Gamma (3 * Real.pi / 2)).2 - (boss1Phi (e_r (3 * Real.pi / 2))).2| ≤ 1 / 100 := by
      have h := (abs_snd_le_norm (boss1Gamma (3 * Real.pi / 2) - boss1Phi (e_r (3 * Real.pi / 2)))).trans
        (norm_le_euclNorm _)
      exact h.trans (boss1Gamma_dist_base (3 * Real.pi / 2))
    have h2 := (abs_le.1 h1).2
    rw [h32_base] at h2
    linarith
  have hdiam : (72 / 10 : ℝ) ≤ euclNorm (boss1Gamma (3 * Real.pi / 4) - boss1Gamma (3 * Real.pi / 2)) := by
    have hle : |(boss1Gamma (3 * Real.pi / 4) - boss1Gamma (3 * Real.pi / 2)).2| ≤
        euclNorm (boss1Gamma (3 * Real.pi / 4) - boss1Gamma (3 * Real.pi / 2)) :=
      (abs_snd_le_norm _).trans (norm_le_euclNorm _)
    have hdiff : (72 / 10 : ℝ) ≤ (boss1Gamma (3 * Real.pi / 4) - boss1Gamma (3 * Real.pi / 2)).2 := by
      change (72 / 10 : ℝ) ≤ (boss1Gamma (3 * Real.pi / 4)).2 - (boss1Gamma (3 * Real.pi / 2)).2
      linarith
    exact hdiff.trans ((le_abs_self _).trans hle)
  have hsum_tri : (72 / 10 : ℝ) ≤
      euclNorm (boss1Gamma (3 * Real.pi / 4) - c) + euclNorm (boss1Gamma (3 * Real.pi / 2) - c) := by
    have hsplit : boss1Gamma (3 * Real.pi / 4) - boss1Gamma (3 * Real.pi / 2) =
        (boss1Gamma (3 * Real.pi / 4) - c) + (c - boss1Gamma (3 * Real.pi / 2)) := by abel
    have hsym : euclNorm (c - boss1Gamma (3 * Real.pi / 2)) =
        euclNorm (boss1Gamma (3 * Real.pi / 2) - c) := by
      unfold euclNorm; apply congrArg Real.sqrt; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    rw [hsplit] at hdiam
    exact hdiam.trans (by rw [← hsym]; exact euclNorm_add_le _ _)
  have hprod_lt : (1 + Real.sqrt 2) * euclNorm (boss1Gamma θ₁ - c) < 36 / 10 := by
    have hnn := euclNorm_nonneg (boss1Gamma θ₁ - c)
    nlinarith
  by_cases hbig : (36 / 10 : ℝ) ≤ euclNorm (boss1Gamma (3 * Real.pi / 4) - c)
  · exact ⟨θ₁, 3 * Real.pi / 4, lt_of_lt_of_le hprod_lt hbig⟩
  · exact ⟨θ₁, 3 * Real.pi / 2, lt_of_lt_of_le hprod_lt (by linarith)⟩

/-- **Corollary 3.3(1c) — Zero 2D Lebesgue measure:**
The image of the Boss #1 curve `γ(θ)` has planar Lebesgue measure `0`. -/
theorem boss1Gamma_measure_zero :
    volume (Set.range boss1Gamma) = 0 := by
  let G : Set Pt := { p : Pt | p.2 = boss1R p.1 }
  have hG_zero : volume G = 0 := volume_graph_eq_zero continuous_boss1R
  let Ψ : Pt → Pt := fun p => boss1Phi (p.2 • e_r p.1)
  have hΨ_diff : Differentiable ℝ Ψ := by
    have hphi : Differentiable ℝ boss1Phi := fun p => (hasFDerivAt_boss1Phi p).differentiableAt
    have hpol : Differentiable ℝ (fun p : Pt => p.2 • e_r p.1) := by
      have heq : (fun p : Pt => p.2 • e_r p.1) = (fun p : Pt => (p.2 * Real.cos p.1, p.2 * Real.sin p.1)) := by
        funext p; rfl
      rw [heq]
      exact (differentiable_snd.mul (Real.differentiable_cos.comp differentiable_fst)).prodMk
        (differentiable_snd.mul (Real.differentiable_sin.comp differentiable_fst))
    exact hphi.comp hpol
  have himg_zero : volume (Ψ '' G) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hΨ_diff.differentiableOn hG_zero
  have hsub : Set.range boss1Gamma ⊆ Ψ '' G := by
    rintro q ⟨θ, rfl⟩
    exact ⟨(θ, boss1R θ), rfl, rfl⟩
  exact measure_mono_null hsub himg_zero

/-- Explicit Fréchet derivative of `boss1PhiInv` (used for local Lipschitzness on compact sets). -/
noncomputable def boss1DPhiInv (q : Pt) : Pt →L[ℝ] Pt :=
  let y := q.2 - (q.1 ^ 4 - q.1 ^ 2)
  let dy : Pt →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ℝ ℝ - (4 * q.1 ^ 3 - 2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ
  let dx : Pt →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ - (16 * y ^ 3 - 8 * y) • dy
  dx.prod dy

lemma hasFDerivAt_boss1PhiInv (q : Pt) : HasFDerivAt boss1PhiInv (boss1DPhiInv q) q := by
  have h1 : HasFDerivAt (fun x : Pt => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Pt => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  set y : ℝ := q.2 - (q.1 ^ 4 - q.1 ^ 2)
  set dy : Pt →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ℝ ℝ - (4 * q.1 ^ 3 - 2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hy : HasFDerivAt (fun x : Pt => x.2 - (x.1 ^ 4 - x.1 ^ 2)) dy q := by
    have hsub := h2.sub ((h1.pow 4).sub (h1.pow 2))
    have hclm : ContinuousLinearMap.snd ℝ ℝ ℝ -
        (((4 : ℕ) • q.1 ^ (4 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
         ((2 : ℕ) • q.1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) = dy := by
      apply ContinuousLinearMap.ext; intro v; simp [dy]; ring
    rw [hclm] at hsub
    exact hsub
  set dx : Pt →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ - (16 * y ^ 3 - 8 * y) • dy
  have hx : HasFDerivAt
      (fun x : Pt => x.1 - 4 * ((x.2 - (x.1 ^ 4 - x.1 ^ 2)) ^ 4 - (x.2 - (x.1 ^ 4 - x.1 ^ 2)) ^ 2)) dx q := by
    have hsub := h1.sub (((hy.pow 4).sub (hy.pow 2)).const_mul (4 : ℝ))
    have hclm : ContinuousLinearMap.fst ℝ ℝ ℝ -
        (4 : ℝ) • (((4 : ℕ) • (q.2 - (q.1 ^ 4 - q.1 ^ 2)) ^ (4 - 1)) • dy -
                   ((2 : ℕ) • (q.2 - (q.1 ^ 4 - q.1 ^ 2)) ^ (2 - 1)) • dy) = dx := by
      apply ContinuousLinearMap.ext; intro v; simp [dx, y]; ring
    rw [hclm] at hsub
    exact hsub
  exact hx.prodMk hy

lemma boss1PhiInv_lipschitz_on_image :
    ∃ L : ℝ, 0 < L ∧ ∀ p₁ ∈ disk (5 / 4), ∀ p₂ ∈ disk (5 / 4),
      euclNorm (p₁ - p₂) ≤ L * euclNorm (boss1Phi p₁ - boss1Phi p₂) := by
  let B : Set Pt := Set.Icc (-8 : ℝ) 8 ×ˢ Set.Icc (-4200 : ℝ) 4200
  have hB_compact : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hB_convex : Convex ℝ B := (convex_Icc _ _).prod (convex_Icc _ _)
  have hmaps : ∀ p ∈ disk (5 / 4), boss1Phi p ∈ B := by
    intro p hp
    have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := hp
    have hp1 : |p.1| ≤ 5 / 4 := by
      have h1 : |p.1| ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg p.2]
      rcases le_or_gt |p.1| (5 / 4 : ℝ) with hle | hgt
      · exact hle
      · exfalso; nlinarith [abs_nonneg p.1]
    have hp2 : |p.2| ≤ 5 / 4 := by
      have h2 : |p.2| ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg p.1]
      rcases le_or_gt |p.2| (5 / 4 : ℝ) with hle | hgt
      · exact hle
      · exfalso; nlinarith [abs_nonneg p.2]
    set u := p.1 + 4 * (p.2 ^ 4 - p.2 ^ 2)
    have hu : |u| ≤ 8 := by
      have hy2 : 0 ≤ p.2 ^ 2 := sq_nonneg p.2
      have hy2_le : p.2 ^ 2 ≤ 25 / 16 := by
        have hsq : |p.2| ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg p.2]
        rw [sq_abs] at hsq; linarith
      have hy2m1 : |p.2 ^ 2 - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have hq : |p.2 ^ 4 - p.2 ^ 2| ≤ 25 / 16 := by
        rw [show p.2 ^ 4 - p.2 ^ 2 = p.2 ^ 2 * (p.2 ^ 2 - 1) by ring, abs_mul, abs_of_nonneg hy2]
        calc p.2 ^ 2 * |p.2 ^ 2 - 1| ≤ (25 / 16 : ℝ) * 1 :=
              mul_le_mul hy2_le hy2m1 (abs_nonneg _) (by norm_num)
          _ = 25 / 16 := mul_one _
      calc |u| ≤ |p.1| + |4 * (p.2 ^ 4 - p.2 ^ 2)| := abs_add_le _ _
        _ = |p.1| + 4 * |p.2 ^ 4 - p.2 ^ 2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ 5 / 4 + 4 * (25 / 16) := by linarith
        _ ≤ 8 := by norm_num
    have hv : |p.2 + (u ^ 4 - u ^ 2)| ≤ 4200 := by
      have hu4 : |u| ^ 4 ≤ 8 ^ 4 := pow_le_pow_left₀ (abs_nonneg u) hu 4
      have hu2 : |u| ^ 2 ≤ 8 ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
      calc |p.2 + (u ^ 4 - u ^ 2)|
          ≤ |p.2| + |u ^ 4 - u ^ 2| := abs_add_le _ _
        _ ≤ |p.2| + (|u ^ 4| + |u ^ 2|) := by linarith [abs_sub (u ^ 4) (u ^ 2)]
        _ = |p.2| + |u| ^ 4 + |u| ^ 2 := by rw [abs_pow, abs_pow]; ring
        _ ≤ 5 / 4 + 8 ^ 4 + 8 ^ 2 := by linarith
        _ ≤ 4200 := by norm_num
    exact ⟨abs_le.1 hu, abs_le.1 hv⟩
  have hD_bound : ∀ q ∈ B, ‖boss1DPhiInv q‖ ≤ (10 ^ 17 : ℝ) := by
    intro q hq
    have hq1 : |q.1| ≤ 8 := abs_le.2 hq.1
    have hq2 : |q.2| ≤ 4200 := abs_le.2 hq.2
    set y : ℝ := q.2 - (q.1 ^ 4 - q.1 ^ 2)
    have hy : |y| ≤ 10 ^ 4 := by
      have h4 : |q.1| ^ 4 ≤ 8 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hq1 4
      have h2 : |q.1| ^ 2 ≤ 8 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq1 2
      calc |y| ≤ |q.2| + |q.1 ^ 4 - q.1 ^ 2| := abs_sub _ _
        _ ≤ |q.2| + (|q.1 ^ 4| + |q.1 ^ 2|) := by linarith [abs_sub (q.1 ^ 4) (q.1 ^ 2)]
        _ = |q.2| + |q.1| ^ 4 + |q.1| ^ 2 := by rw [abs_pow, abs_pow]; ring
        _ ≤ 4200 + 8 ^ 4 + 8 ^ 2 := by linarith
        _ ≤ 10 ^ 4 := by norm_num
    have hg1 : |4 * q.1 ^ 3 - 2 * q.1| ≤ 3000 := by
      have h3 : |q.1| ^ 3 ≤ 8 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hq1 3
      calc |4 * q.1 ^ 3 - 2 * q.1| ≤ |4 * q.1 ^ 3| + |2 * q.1| := abs_sub _ _
        _ = 4 * |q.1| ^ 3 + 2 * |q.1| := by
              rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                  abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 4 * 8 ^ 3 + 2 * 8 := by linarith
        _ ≤ 3000 := by norm_num
    have hf1 : |16 * y ^ 3 - 8 * y| ≤ 2 * 10 ^ 13 := by
      have h3 : |y| ^ 3 ≤ (10 ^ 4 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hy 3
      calc |16 * y ^ 3 - 8 * y| ≤ |16 * y ^ 3| + |8 * y| := abs_sub _ _
        _ = 16 * |y| ^ 3 + 8 * |y| := by
              rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 16),
                  abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        _ ≤ 16 * (10 ^ 4 : ℝ) ^ 3 + 8 * 10 ^ 4 := by linarith
        _ ≤ 2 * 10 ^ 13 := by norm_num
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    have hv1 : |v.1| ≤ ‖v‖ := abs_fst_le_norm v
    have hv2 : |v.2| ≤ ‖v‖ := abs_snd_le_norm v
    set g1 := 4 * q.1 ^ 3 - 2 * q.1
    set f1 := 16 * y ^ 3 - 8 * y
    set dyv := v.2 - g1 * v.1
    have hdyv : |dyv| ≤ 3001 * ‖v‖ := by
      calc |v.2 - g1 * v.1| ≤ |v.2| + |g1 * v.1| := abs_sub _ _
        _ = |v.2| + |g1| * |v.1| := by rw [abs_mul]
        _ ≤ ‖v‖ + 3000 * ‖v‖ := add_le_add hv2 (mul_le_mul hg1 hv1 (abs_nonneg _) (by norm_num))
        _ = 3001 * ‖v‖ := by ring
    have hsnd : |dyv| ≤ (10 ^ 17 : ℝ) * ‖v‖ := by nlinarith [norm_nonneg v]
    have hfst : |v.1 - f1 * dyv| ≤ (10 ^ 17 : ℝ) * ‖v‖ := by
      calc |v.1 - f1 * dyv| ≤ |v.1| + |f1 * dyv| := abs_sub _ _
        _ = |v.1| + |f1| * |dyv| := by rw [abs_mul]
        _ ≤ ‖v‖ + (2 * 10 ^ 13) * (3001 * ‖v‖) :=
            add_le_add hv1 (mul_le_mul hf1 hdyv (abs_nonneg _) (by positivity))
        _ ≤ (10 ^ 17 : ℝ) * ‖v‖ := by nlinarith [norm_nonneg v]
    rw [norm_pt_eq]
    exact max_le hfst hsnd
  refine ⟨2 * (10 ^ 17 : ℝ), by positivity, fun p₁ hp₁ p₂ hp₂ => ?_⟩
  have hmvt := hB_convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := boss1PhiInv) (f' := boss1DPhiInv)
    (fun x _ => (hasFDerivAt_boss1PhiInv x).hasFDerivWithinAt)
    hD_bound (hmaps p₂ hp₂) (hmaps p₁ hp₁)
  rw [boss1Phi_left_inv, boss1Phi_left_inv] at hmvt
  calc euclNorm (p₁ - p₂) ≤ 2 * ‖p₁ - p₂‖ := euclNorm_le_two_mul_norm _
    _ ≤ 2 * ((10 ^ 17 : ℝ) * ‖boss1Phi p₁ - boss1Phi p₂‖) := by linarith
    _ = 2 * (10 ^ 17 : ℝ) * ‖boss1Phi p₁ - boss1Phi p₂‖ := by ring
    _ ≤ 2 * (10 ^ 17 : ℝ) * euclNorm (boss1Phi p₁ - boss1Phi p₂) :=
        mul_le_mul_of_nonneg_left (norm_le_euclNorm _) (by positivity)

private lemma boss1_low_freq_bound (m : ℕ) :
    Real.pi * MBound boss1A boss1W m / (boss1W (m + 1) : ℝ) ≤ boss1A (m + 1) / 4 := by
  have h72 : ∀ n : ℕ, 72 * ((n + 30 : ℕ) : ℝ) ≤ (4 / 3 : ℝ) ^ (n + 30) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 30 = (n + 30) + 1 by omega, pow_succ]
      push_cast at ih ⊢
      linarith
  have hω_eq : (boss1W (m + 1) : ℝ) = (2 : ℝ) ^ ((m + 31) ^ 2) := by
    simp only [boss1W, Nat.cast_pow, Nat.cast_ofNat]
  have ha_eq : boss1A (m + 1) = ((3 : ℝ) ^ (m + 31))⁻¹ := by
    simp only [boss1A, inv_pow]
  have hω_pos : (0 : ℝ) < (boss1W (m + 1) : ℝ) := by rw [hω_eq]; positivity
  have hM_le : MBound boss1A boss1W m ≤ (m : ℝ) * (2 : ℝ) ^ ((m + 30) ^ 2) := by
    unfold MBound
    calc ∑ n ∈ Finset.Icc 1 m, boss1A n * (boss1W n : ℝ)
        ≤ ∑ _n ∈ Finset.Icc 1 m, (2 : ℝ) ^ ((m + 30) ^ 2) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hnN : n ≤ m := (Finset.mem_Icc.1 hn).2
          have ha1 : boss1A n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have hw : (boss1W n : ℝ) ≤ (2 : ℝ) ^ ((m + 30) ^ 2) := by
            simp only [boss1W, Nat.cast_pow, Nat.cast_ofNat]
            exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
          calc boss1A n * (boss1W n : ℝ)
              ≤ 1 * (2 : ℝ) ^ ((m + 30) ^ 2) := mul_le_mul ha1 hw (by positivity) (by norm_num)
            _ = (2 : ℝ) ^ ((m + 30) ^ 2) := one_mul _
      _ = (m : ℝ) * (2 : ℝ) ^ ((m + 30) ^ 2) := by simp [Finset.sum_const, Nat.card_Icc]
  have hdenom : boss1A (m + 1) * (boss1W (m + 1) : ℝ) =
      (2 / 3 : ℝ) * (4 / 3 : ℝ) ^ (m + 30) * (2 : ℝ) ^ ((m + 30) ^ 2) := by
    rw [ha_eq, hω_eq]
    have h2pow : (2 : ℝ) ^ ((m + 31) ^ 2) = (2 : ℝ) * (4 : ℝ) ^ (m + 30) * (2 : ℝ) ^ ((m + 30) ^ 2) := by
      have hexp : (m + 31) ^ 2 = (m + 30) ^ 2 + 2 * (m + 30) + 1 := by ring
      rw [hexp, pow_add, pow_add, pow_one, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
      generalize (2 : ℝ) ^ ((m + 30) ^ 2) = A; ring
    have h3pow : (3 : ℝ) ^ (m + 31) = (3 : ℝ) * (3 : ℝ) ^ (m + 30) := by
      rw [show m + 31 = (m + 30) + 1 by omega, pow_succ]; ring
    rw [h2pow, h3pow, div_pow, mul_inv]
    generalize (2 : ℝ) ^ ((m + 30) ^ 2) = A; ring
  rw [div_le_iff₀ hω_pos]
  have hM_nn : 0 ≤ MBound boss1A boss1W m :=
    Finset.sum_nonneg (fun n _ => by dsimp only [boss1A, boss1W]; positivity)
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hm_le : (m : ℝ) ≤ ((m + 30 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 30)
  have h1 : Real.pi * MBound boss1A boss1W m ≤ 4 * ((m + 30 : ℕ) : ℝ) * (2 : ℝ) ^ ((m + 30) ^ 2) := by
    calc Real.pi * MBound boss1A boss1W m
        ≤ 4 * MBound boss1A boss1W m := mul_le_mul_of_nonneg_right (le_of_lt hpi4) hM_nn
      _ ≤ 4 * ((m : ℝ) * (2 : ℝ) ^ ((m + 30) ^ 2)) := mul_le_mul_of_nonneg_left hM_le (by norm_num)
      _ ≤ 4 * (((m + 30 : ℕ) : ℝ) * (2 : ℝ) ^ ((m + 30) ^ 2)) := by gcongr
      _ = 4 * ((m + 30 : ℕ) : ℝ) * (2 : ℝ) ^ ((m + 30) ^ 2) := by rw [mul_assoc]
  have hcoef : 4 * ((m + 30 : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * ((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ (m + 30)) := by
    linarith [h72 m]
  calc Real.pi * MBound boss1A boss1W m
      ≤ 4 * ((m + 30 : ℕ) : ℝ) * (2 : ℝ) ^ ((m + 30) ^ 2) := h1
    _ ≤ ((1 / 4 : ℝ) * ((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ (m + 30))) * (2 : ℝ) ^ ((m + 30) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = boss1A (m + 1) / 4 * (boss1W (m + 1) : ℝ) := by
        rw [show boss1A (m + 1) / 4 * (boss1W (m + 1) : ℝ) =
              (boss1A (m + 1) * (boss1W (m + 1) : ℝ)) / 4 by ring, hdenom]
        generalize (2 : ℝ) ^ ((m + 30) ^ 2) = A; ring

set_option maxHeartbeats 400000 in
/-- **Corollary 3.3(1d) — Infinite `p`-variation for EVERY `p > 0`:**
For every `p > 0` and every `M : ℝ`, there exists a strictly increasing partition of `[0, 2π]`
whose `p`-variation sum along `boss1Gamma` exceeds `M`. -/
theorem boss1Gamma_infinite_p_variation :
    ∀ p : ℝ, 0 < p → ∀ M : ℝ,
      ∃ (N : ℕ) (t : Fin (N + 1) → ℝ),
        (∀ i, t i ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
        StrictMono t ∧
        M < ∑ i : Fin N, (euclNorm (boss1Gamma (t i.succ) - boss1Gamma (t i.castSucc))) ^ p := by
  intro p hp M
  obtain ⟨L, hL_pos, hL_lip⟩ := boss1PhiInv_lipschitz_on_image
  -- Pick a single level `m : ℕ` large enough that `ω_{m+1} * (3 / (4 L) * a_{m+1}) ^ p > M`.
  set c : ℝ := 3 / (4 * L)
  have hc_pos : 0 < c := by positivity
  have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc_pos p
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * p)
  obtain ⟨B, hB⟩ := exists_nat_ge (max M 0 / c ^ p + 1)
  obtain ⟨m, hm_K, hm_B⟩ : ∃ m : ℕ, K ≤ m ∧ B ≤ m := ⟨max K B, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨ωm, hωm_def⟩ : ∃ ωm : ℕ, ωm = boss1W (m + 1) := ⟨boss1W (m + 1), rfl⟩
  have hωm_pos : 0 < ωm := by rw [hωm_def]; dsimp only [boss1W]; positivity
  have hωm_pos_r : (0 : ℝ) < (ωm : ℝ) := Nat.cast_pos.2 hωm_pos
  -- Explicit strictly increasing partition of `[0, 2π]` with `ωm` half-periods of level `m + 1`.
  let t : Fin (ωm + 1) → ℝ := fun i =>
    (((i : ℕ) + (m + 1) : ℕ) * Real.pi - ((m + 1 : ℕ) : ℝ)) / (ωm : ℝ)
  have ht_mem : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    intro i
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    constructor
    · refine div_nonneg ?_ (le_of_lt hωm_pos_r)
      have hge : ((m + 1 : ℕ) : ℝ) ≤ (((i : ℕ) + (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left (m + 1) (i : ℕ)
      nlinarith only [hge, hpi3, hm1_pos]
    · rw [div_le_iff₀ hωm_pos_r]
      have hi_le : (i : ℕ) ≤ ωm := Nat.lt_succ_iff.1 i.2
      have hm_le_ω : m + 1 ≤ ωm := by
        rw [hωm_def]
        dsimp only [boss1W]
        have hexp : m + 1 ≤ (m + 1 + 30) ^ 2 :=
          le_trans (by omega : m + 1 ≤ m + 1 + 30) (Nat.le_self_pow (by decide : 2 ≠ 0) _)
        exact le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) hexp)
      have hcast : (((i : ℕ) + (m + 1) : ℕ) : ℝ) ≤ 2 * (ωm : ℝ) := by
        have hnat : (i : ℕ) + (m + 1) ≤ 2 * ωm := by omega
        exact_mod_cast hnat
      nlinarith only [hcast, Real.pi_pos, hm1_pos]
  have ht_mono : StrictMono t := by
    intro i j hij
    dsimp only [t]
    refine div_lt_div_of_pos_right ?_ hωm_pos_r
    have hlt : (((i : ℕ) + (m + 1) : ℕ) : ℝ) < (((j : ℕ) + (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_lt_add_right hij (m + 1)
    nlinarith only [hlt, Real.pi_pos]
  -- Lower bound on each step `i : Fin ωm`.
  have hstep_lower : ∀ i : Fin ωm,
      c * boss1A (m + 1) ≤ euclNorm (boss1Gamma (t i.succ) - boss1Gamma (t i.castSucc)) := by
    intro i
    set θ₁ := t i.castSucc
    set θ₂ := t i.succ
    have hθ_diff : θ₂ - θ₁ = Real.pi / (ωm : ℝ) := by
      dsimp only [θ₁, θ₂, t]
      rw [Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
    -- Split `boss1R` into partial sum `≤ m`, level `m + 1`, and tail `≥ m + 2`.
    have hsplit : ∀ θ : ℝ,
        boss1R θ = rPart 1 boss1A boss1W boss1Phase m θ +
          boss1A (m + 1) * Real.cos ((ωm : ℝ) * θ + ((m + 1 : ℕ) : ℝ)) +
          ∑' k : ℕ, boss1A (k + (m + 1) + 1) *
            Real.cos ((boss1W (k + (m + 1) + 1) : ℝ) * θ + boss1Phase (k + (m + 1) + 1)) := by
      intro θ
      let f : ℕ → ℝ := fun n =>
        boss1A (n + 1) * Real.cos ((boss1W (n + 1) : ℝ) * θ + boss1Phase (n + 1))
      have hf_sum : Summable f :=
        boss1A_summable_and_tsum.1.of_norm_bounded (fun n => by
          rw [Real.norm_eq_abs]
          dsimp only [f]
          rw [abs_mul, abs_of_pos (by dsimp only [boss1A]; positivity)]
          calc boss1A (n + 1) * |Real.cos _| ≤ boss1A (n + 1) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by dsimp only [boss1A]; positivity)
            _ = boss1A (n + 1) := mul_one _)
      have hts := hf_sum.sum_add_tsum_nat_add (m + 1)
      rw [Finset.sum_range_succ] at hts
      have hpart : 1 + ∑ k ∈ Finset.range m, f k = rPart 1 boss1A boss1W boss1Phase m θ := by
        unfold rPart
        apply congrArg (1 + ·)
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc]; rw [Finset.mem_range] at hk; omega
        · intro a _ b _ h; omega
        · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.2 (by omega), by omega⟩
        · intro k _; rfl
      have htail : (∑' k : ℕ, f (k + (m + 1))) =
          ∑' k : ℕ, boss1A (k + (m + 1) + 1) *
            Real.cos ((boss1W (k + (m + 1) + 1) : ℝ) * θ + boss1Phase (k + (m + 1) + 1)) := rfl
      have hfm : f m = boss1A (m + 1) * Real.cos ((ωm : ℝ) * θ + ((m + 1 : ℕ) : ℝ)) := by
        dsimp only [f, boss1Phase]
        rw [hωm_def]
      unfold boss1R rLim
      change 1 + ∑' n : ℕ, f n = _
      rw [← hts, hfm, htail]
      linarith [hpart]
    -- Bound tail at any `θ` by `boss1A (m + 1) / 2`.
    have htail_le : ∀ θ : ℝ,
        |∑' k : ℕ, boss1A (k + (m + 1) + 1) *
          Real.cos ((boss1W (k + (m + 1) + 1) : ℝ) * θ + boss1Phase (k + (m + 1) + 1))| ≤
        boss1A (m + 1) / 2 := by
      intro θ
      have hgeom : Summable (fun k : ℕ => ((3 : ℝ)⁻¹) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have ha_shift : (fun k : ℕ => boss1A (k + (m + 1) + 1)) =
          (fun k : ℕ => (boss1A (m + 1) * (3 : ℝ)⁻¹) * ((3 : ℝ)⁻¹) ^ k) := by
        funext k
        dsimp only [boss1A]
        rw [show k + (m + 1) + 1 + 30 = (m + 1 + 30) + 1 + k by omega, pow_add, pow_add, pow_one]
      have ha_sum : Summable (fun k : ℕ => boss1A (k + (m + 1) + 1)) := by
        rw [ha_shift]; exact hgeom.mul_left _
      have ha_tsum : ∑' k : ℕ, boss1A (k + (m + 1) + 1) = boss1A (m + 1) / 2 := by
        rw [ha_shift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      have hterm : ∀ k : ℕ,
          ‖boss1A (k + (m + 1) + 1) *
            Real.cos ((boss1W (k + (m + 1) + 1) : ℝ) * θ + boss1Phase (k + (m + 1) + 1))‖ ≤
          boss1A (k + (m + 1) + 1) := by
        intro k
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by dsimp only [boss1A]; positivity)]
        calc boss1A (k + (m + 1) + 1) * |Real.cos _| ≤ boss1A (k + (m + 1) + 1) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by dsimp only [boss1A]; positivity)
          _ = boss1A (k + (m + 1) + 1) := mul_one _
      rw [← Real.norm_eq_abs, ← ha_tsum]
      have hfs := ha_sum.of_norm_bounded hterm
      exact (norm_tsum_le_tsum_norm hfs.norm).trans (hfs.norm.tsum_le_tsum hterm ha_sum)
    -- Bound low-frequency change by `boss1A (m + 1) / 4`.
    have hlow : |rPart 1 boss1A boss1W boss1Phase m θ₂ - rPart 1 boss1A boss1W boss1Phase m θ₁| ≤
        boss1A (m + 1) / 4 := by
      have ha_nn : ∀ n ≥ 1, 0 ≤ boss1A n := fun n _ => by dsimp only [boss1A]; positivity
      have h1 := abs_rPart_sub_le (R₀ := 1) (ω := boss1W) (φ := boss1Phase) ha_nn m θ₂ θ₁
      rw [hθ_diff, abs_of_pos (div_pos Real.pi_pos hωm_pos_r)] at h1
      have h2 : MBound boss1A boss1W m * (Real.pi / (ωm : ℝ)) =
          Real.pi * MBound boss1A boss1W m / (boss1W (m + 1) : ℝ) := by
        rw [hωm_def]; ring
      rw [h2] at h1
      exact h1.trans (boss1_low_freq_bound m)
    -- Exact swing of level `m + 1` cosine: `|cos₂ - cos₁| = 2`.
    have hcos_swing :
        |Real.cos ((ωm : ℝ) * θ₂ + ((m + 1 : ℕ) : ℝ)) -
         Real.cos ((ωm : ℝ) * θ₁ + ((m + 1 : ℕ) : ℝ))| = 2 := by
      have ha1 : (ωm : ℝ) * θ₁ + ((m + 1 : ℕ) : ℝ) = (((i : ℕ) + (m + 1) : ℕ) : ℝ) * Real.pi := by
        dsimp only [θ₁, t]
        rw [mul_div_cancel₀ _ (ne_of_gt hωm_pos_r), Fin.val_castSucc]
        ring
      have ha2 : (ωm : ℝ) * θ₂ + ((m + 1 : ℕ) : ℝ) = ((((i : ℕ) + (m + 1)) + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp only [θ₂, t]
        rw [mul_div_cancel₀ _ (ne_of_gt hωm_pos_r)]
        have hnat : ((i.succ : ℕ) + (m + 1)) = ((i : ℕ) + (m + 1)) + 1 := by
          rw [Fin.val_succ]; omega
        rw [hnat]; push_cast; ring
      rw [ha1, ha2, Real.cos_nat_mul_pi, Real.cos_nat_mul_pi, pow_succ]
      set sgn : ℝ := (-1 : ℝ) ^ ((i : ℕ) + (m + 1))
      have hsgn : |sgn| = 1 := by
        dsimp only [sgn]; rw [abs_pow, abs_neg, abs_one, one_pow]
      calc |sgn * (-1) - sgn| = |sgn * (-2)| := by ring_nf
        _ = |sgn| * |-2| := abs_mul _ _
        _ = 2 := by rw [hsgn]; norm_num
    -- Combine into `|boss1R θ₂ - boss1R θ₁| ≥ (3/4) * boss1A (m + 1)`.
    have hR_swing : (3 / 4 : ℝ) * boss1A (m + 1) ≤ |boss1R θ₂ - boss1R θ₁| := by
      set Ldiff := rPart 1 boss1A boss1W boss1Phase m θ₂ - rPart 1 boss1A boss1W boss1Phase m θ₁
      set Mdiff := boss1A (m + 1) * (Real.cos ((ωm : ℝ) * θ₂ + ((m + 1 : ℕ) : ℝ)) -
                    Real.cos ((ωm : ℝ) * θ₁ + ((m + 1 : ℕ) : ℝ)))
      set T₁ := ∑' k : ℕ, boss1A (k + (m + 1) + 1) *
          Real.cos ((boss1W (k + (m + 1) + 1) : ℝ) * θ₁ + boss1Phase (k + (m + 1) + 1))
      set T₂ := ∑' k : ℕ, boss1A (k + (m + 1) + 1) *
          Real.cos ((boss1W (k + (m + 1) + 1) : ℝ) * θ₂ + boss1Phase (k + (m + 1) + 1))
      have htot : boss1R θ₂ - boss1R θ₁ = Mdiff + (Ldiff + (T₂ - T₁)) := by
        rw [hsplit θ₂, hsplit θ₁]; dsimp only [Ldiff, Mdiff, T₁, T₂]; ring
      have hM : |Mdiff| = 2 * boss1A (m + 1) := by
        dsimp only [Mdiff]
        rw [abs_mul, abs_of_pos (by dsimp only [boss1A]; positivity), hcos_swing, mul_comm]
      have hT : |T₂ - T₁| ≤ boss1A (m + 1) := by
        calc |T₂ - T₁| ≤ |T₂| + |T₁| := abs_sub _ _
          _ ≤ boss1A (m + 1) / 2 + boss1A (m + 1) / 2 := add_le_add (htail_le θ₂) (htail_le θ₁)
          _ = boss1A (m + 1) := by ring
      have hpert : |Ldiff + (T₂ - T₁)| ≤ (5 / 4 : ℝ) * boss1A (m + 1) := by
        calc |Ldiff + (T₂ - T₁)| ≤ |Ldiff| + |T₂ - T₁| := abs_add_le _ _
          _ ≤ boss1A (m + 1) / 4 + boss1A (m + 1) := add_le_add hlow hT
          _ = (5 / 4 : ℝ) * boss1A (m + 1) := by ring
      have hrev : |Mdiff| - |Ldiff + (T₂ - T₁)| ≤ |Mdiff + (Ldiff + (T₂ - T₁))| := by
        have := abs_add_le (Mdiff + (Ldiff + (T₂ - T₁))) (-(Ldiff + (T₂ - T₁)))
        rw [add_neg_cancel_right, abs_neg] at this
        linarith
      rw [htot]
      linarith
    -- Reverse triangle inequality on polar points + `boss1PhiInv` Lipschitzness!
    have hp₁ : boss1R θ₁ • e_r θ₁ ∈ disk (5 / 4) :=
      mem_disk_polar (by linarith [(boss1R_bounds θ₁).2.1]) (boss1R_bounds θ₁).2.2 θ₁
    have hp₂ : boss1R θ₂ • e_r θ₂ ∈ disk (5 / 4) :=
      mem_disk_polar (by linarith [(boss1R_bounds θ₂).2.1]) (boss1R_bounds θ₂).2.2 θ₂
    have heucl_pol : |boss1R θ₂ - boss1R θ₁| ≤ euclNorm (boss1R θ₂ • e_r θ₂ - boss1R θ₁ • e_r θ₁) := by
      have h1 : euclNorm (boss1R θ₁ • e_r θ₁) = boss1R θ₁ := by
        rw [euclNorm_smul (by linarith [(boss1R_bounds θ₁).2.1])]
        have : euclNorm (e_r θ₁) = 1 := by unfold euclNorm e_r; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
        rw [this, mul_one]
      have h2 : euclNorm (boss1R θ₂ • e_r θ₂) = boss1R θ₂ := by
        rw [euclNorm_smul (by linarith [(boss1R_bounds θ₂).2.1])]
        have : euclNorm (e_r θ₂) = 1 := by unfold euclNorm e_r; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
        rw [this, mul_one]
      calc |boss1R θ₂ - boss1R θ₁|
          = |euclNorm (boss1R θ₂ • e_r θ₂) - euclNorm (boss1R θ₁ • e_r θ₁)| := by rw [h1, h2]
        _ ≤ euclNorm (boss1R θ₂ • e_r θ₂ - boss1R θ₁ • e_r θ₁) := abs_euclNorm_sub_le _ _
    have hlip := hL_lip _ hp₂ _ hp₁
    have hcomb : (3 / 4 : ℝ) * boss1A (m + 1) ≤ L * euclNorm (boss1Gamma θ₂ - boss1Gamma θ₁) :=
      hR_swing.trans (heucl_pol.trans hlip)
    calc c * boss1A (m + 1) = ((3 / 4 : ℝ) * boss1A (m + 1)) / L := by dsimp only [c]; ring
      _ ≤ (L * euclNorm (boss1Gamma θ₂ - boss1Gamma θ₁)) / L := div_le_div_of_nonneg_right hcomb (le_of_lt hL_pos)
      _ = euclNorm (boss1Gamma θ₂ - boss1Gamma θ₁) := mul_div_cancel_left₀ _ (ne_of_gt hL_pos)
  -- Sum over all `ωm` steps and show `ωm * (c * a_{m+1})^p > M`.
  refine ⟨ωm, t, ht_mem, ht_mono, ?_⟩
  have hsum_ge : (ωm : ℝ) * (c * boss1A (m + 1)) ^ p ≤
      ∑ i : Fin ωm, (euclNorm (boss1Gamma (t i.succ) - boss1Gamma (t i.castSucc))) ^ p := by
    calc (ωm : ℝ) * (c * boss1A (m + 1)) ^ p
        = ∑ _i : Fin ωm, (c * boss1A (m + 1)) ^ p := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin ωm, (euclNorm (boss1Gamma (t i.succ) - boss1Gamma (t i.castSucc))) ^ p := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact Real.rpow_le_rpow (by dsimp only [boss1A]; positivity) (hstep_lower i) (le_of_lt hp)
  have hbig : M < (ωm : ℝ) * (c * boss1A (m + 1)) ^ p := by
    set d : ℕ := m + 31
    have hd_ge_K : K ≤ d := by dsimp only [d]; omega
    have hd_ge_B : B ≤ d := by dsimp only [d]; omega
    have hω_eq : (ωm : ℝ) = (2 : ℝ) ^ (d ^ 2) := by
      rw [hωm_def]
      change ((2 ^ (d ^ 2) : ℕ) : ℝ) = (2 : ℝ) ^ (d ^ 2)
      rw [Nat.cast_pow, Nat.cast_ofNat]
    have ha_eq : boss1A (m + 1) = ((3 : ℝ) ^ d)⁻¹ := by
      change ((3 : ℝ)⁻¹) ^ d = ((3 : ℝ) ^ d)⁻¹
      rw [inv_pow]
    have h3p : ((3 : ℝ) ^ d) ^ p ≤ (2 : ℝ) ^ (K * d) := by
      have h3_le : (3 : ℝ) ^ d ≤ (2 : ℝ) ^ (2 * d) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ 2) d
      calc ((3 : ℝ) ^ d) ^ p
          ≤ ((2 : ℝ) ^ (2 * d)) ^ p := Real.rpow_le_rpow (by positivity) h3_le (le_of_lt hp)
        _ = (2 : ℝ) ^ ((2 * d : ℕ) * p) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ ≤ (2 : ℝ) ^ ((K * d : ℕ) : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            nlinarith only [hK, hd_nn]
        _ = (2 : ℝ) ^ (K * d) := Real.rpow_natCast 2 (K * d)
    have hratio : (d : ℝ) ≤ (ωm : ℝ) * (boss1A (m + 1)) ^ p := by
      rw [hω_eq, ha_eq, Real.inv_rpow (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h2d : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := d))
      have hexp : d + K * d ≤ d ^ 2 := by
        have h1 : d + K * d = (K + 1) * d := by ring
        have h2 : K + 1 ≤ d := by dsimp only [d]; omega
        nlinarith only [h1, h2]
      calc (d : ℝ) * ((3 : ℝ) ^ d) ^ p
          ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (K * d) := mul_le_mul h2d h3p (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (d + K * d) := (pow_add _ _ _).symm
        _ ≤ (2 : ℝ) ^ (d ^ 2) := pow_le_pow_right₀ (by norm_num) hexp
    have hd_gt : max M 0 / c ^ p < (d : ℝ) := by
      have hBd : (B : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_B
      linarith
    have hprod_gt : max M 0 < c ^ p * (d : ℝ) := by
      have := (div_lt_iff₀ hcp_pos).1 hd_gt
      linarith
    have hrpow_mul : (c * boss1A (m + 1)) ^ p = c ^ p * (boss1A (m + 1)) ^ p :=
      Real.mul_rpow (le_of_lt hc_pos) (by dsimp only [boss1A]; positivity)
    rw [hrpow_mul]
    have h1 : c ^ p * (d : ℝ) ≤ (ωm : ℝ) * (c ^ p * (boss1A (m + 1)) ^ p) := by
      calc c ^ p * (d : ℝ) ≤ c ^ p * ((ωm : ℝ) * (boss1A (m + 1)) ^ p) :=
            mul_le_mul_of_nonneg_left hratio (le_of_lt hcp_pos)
        _ = (ωm : ℝ) * (c ^ p * (boss1A (m + 1)) ^ p) := by ring
    linarith [le_max_left M 0]
  exact lt_of_lt_of_le hbig hsum_ge

/-! ## Boss #2 Spiral Arm Geometry, Distinct Side Lengths, Zero Area, and Infinite `p`-Variation -/

/-- Left inverse identity for `boss2Phi` (completing global bijectivity together with `boss2Phi_rightInv`). -/
theorem boss2Phi_leftInv (p : Pt) : boss2PhiInv (boss2Phi p) = p := by
  apply Prod.ext <;> dsimp [boss2Phi, boss2PhiInv] <;> ring

/-- Warped logarithmic spiral arm `γ_{B2}(θ) = Φ_{B2}((1 / ln(θ + 3)) e_r(θ))` for `θ ≥ 0`. -/
noncomputable def boss2Spiral (θ : ℝ) : Pt := boss2Phi (boss2LogG θ • e_r θ)

/-- **Corollary 4.2(1a) — Continuous injective spiral embedding without self-intersections:**
`boss2Spiral` is continuous and injective on `[0, ∞)` (and avoids `(0, 0)`). -/
theorem boss2Spiral_embedding :
    ContinuousOn boss2Spiral (Set.Ici (0 : ℝ)) ∧
    Set.InjOn boss2Spiral (Set.Ici (0 : ℝ)) ∧
    ∀ θ ≥ (0 : ℝ), boss2Spiral θ ≠ 0 := by
  have hcont_phi : Continuous boss2Phi := by unfold boss2Phi; fun_prop
  have hcont_er : Continuous e_r := by unfold e_r; fun_prop
  have hcont_g : ContinuousOn boss2LogG (Set.Ici (0 : ℝ)) := fun θ hθ =>
    (hasDerivAt_boss2LogG hθ).continuousAt.continuousWithinAt
  have hcont : ContinuousOn boss2Spiral (Set.Ici (0 : ℝ)) :=
    hcont_phi.comp_continuousOn (hcont_g.smul hcont_er.continuousOn)
  have hinj : Set.InjOn boss2Spiral (Set.Ici (0 : ℝ)) := by
    intro θ₁ h₁ θ₂ h₂ hEq
    have hpol : boss2LogG θ₁ • e_r θ₁ = boss2LogG θ₂ • e_r θ₂ := by
      have := congrArg boss2PhiInv hEq
      simpa only [boss2Spiral, boss2Phi_leftInv] using this
    have hg1 : 0 < boss2LogG θ₁ := boss2LogG_pos h₁
    have hg2 : 0 < boss2LogG θ₂ := boss2LogG_pos h₂
    have hg_eq : boss2LogG θ₁ = boss2LogG θ₂ := by
      have h1 : euclNorm (boss2LogG θ₁ • e_r θ₁) = boss2LogG θ₁ := by
        rw [euclNorm_smul (le_of_lt hg1)]
        have : euclNorm (e_r θ₁) = 1 := by unfold euclNorm e_r; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
        rw [this, mul_one]
      have h2 : euclNorm (boss2LogG θ₂ • e_r θ₂) = boss2LogG θ₂ := by
        rw [euclNorm_smul (le_of_lt hg2)]
        have : euclNorm (e_r θ₂) = 1 := by unfold euclNorm e_r; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
        rw [this, mul_one]
      rw [← h1, ← h2, hpol]
    exact boss2LogG_strictAnti.injOn h₁ h₂ hg_eq
  have hnz : ∀ θ ≥ (0 : ℝ), boss2Spiral θ ≠ 0 := by
    intro θ hθ h0
    have hpol : boss2LogG θ • e_r θ = 0 := by
      have := congrArg boss2PhiInv h0
      simpa only [boss2Spiral, boss2Phi_leftInv, boss2PhiInv_zero] using this
    have hg : 0 < boss2LogG θ := boss2LogG_pos hθ
    have hnorm : euclNorm (boss2LogG θ • e_r θ) = boss2LogG θ := by
      rw [euclNorm_smul (le_of_lt hg)]
      have : euclNorm (e_r θ) = 1 := by unfold euclNorm e_r; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
      rw [this, mul_one]
    rw [hpol] at hnorm
    have hzero : euclNorm (0 : Pt) = 0 := by unfold euclNorm; norm_num
    linarith
  exact ⟨hcont, hinj, hnz⟩

/-- **Corollary 4.2(1b) — Zero 2D Lebesgue measure:**
The warped logarithmic spiral arm together with its limit point `{0}` has planar Lebesgue measure `0`. -/
theorem boss2Spiral_measure_zero :
    volume (boss2Spiral '' Set.Ici (0 : ℝ) ∪ {(0 : Pt)}) = 0 := by
  let L : Set Pt := Set.Ici (0 : ℝ) ×ˢ {(0 : ℝ)}
  have hL_zero : volume L = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, mul_zero]
  let Ψ : Pt → Pt := fun p => boss2Spiral p.1
  have hΨ_diff : DifferentiableOn ℝ Ψ L := by
    intro p hp
    have hp1 : 0 ≤ p.1 := hp.1
    have h1 : HasFDerivAt (fun q : Pt => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hg : HasDerivAt boss2LogG (boss2LogGDeriv p.1) p.1 := hasDerivAt_boss2LogG hp1
    have hcos : HasDerivAt Real.cos (-Real.sin p.1) p.1 := Real.hasDerivAt_cos p.1
    have hsin : HasDerivAt Real.sin (Real.cos p.1) p.1 := Real.hasDerivAt_sin p.1
    have hpol1 : HasDerivAt (fun θ => boss2LogG θ * Real.cos θ)
        (boss2LogGDeriv p.1 * Real.cos p.1 + boss2LogG p.1 * (-Real.sin p.1)) p.1 := hg.mul hcos
    have hpol2 : HasDerivAt (fun θ => boss2LogG θ * Real.sin θ)
        (boss2LogGDeriv p.1 * Real.sin p.1 + boss2LogG p.1 * Real.cos p.1) p.1 := hg.mul hsin
    have hpol_d : DifferentiableAt ℝ (fun θ => boss2LogG θ • e_r θ) p.1 :=
      (hpol1.differentiableAt).prodMk (hpol2.differentiableAt)
    have hsp_d : DifferentiableAt ℝ boss2Spiral p.1 :=
      (hasFDerivAt_boss2Phi _).differentiableAt.comp p.1 hpol_d
    exact (hsp_d.comp p h1.differentiableAt).differentiableWithinAt
  have himg_zero : volume (Ψ '' L) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hΨ_diff hL_zero
  have heq : boss2Spiral '' Set.Ici (0 : ℝ) = Ψ '' L := by
    ext q
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨(θ, 0), ⟨hθ, rfl⟩, rfl⟩
    · rintro ⟨⟨θ, _⟩, ⟨hθ, _⟩, rfl⟩
      exact ⟨θ, hθ, rfl⟩
  have hzero_pt : volume ({(0 : Pt)} : Set Pt) = 0 := by
    have hs : ({(0 : Pt)} : Set Pt) = {(0 : ℝ)} ×ˢ {(0 : ℝ)} := by
      ext ⟨x, y⟩; simp [Prod.ext_iff]
    rw [hs, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, mul_zero]
  rw [heq]
  exact measure_union_null himg_zero hzero_pt

/-- Explicit Lipschitz bound for `boss2PhiInv` on `boss2Phi(disk 1)`:
`‖p₁ - p₂‖₂ ≤ 10 ‖boss2Phi p₁ - boss2Phi p₂‖₂`. -/
lemma boss2PhiInv_lipschitz_on_disk1 {p₁ p₂ : Pt} (hp₁ : p₁ ∈ disk 1) (hp₂ : p₂ ∈ disk 1) :
    euclNorm (p₁ - p₂) ≤ 10 * euclNorm (boss2Phi p₁ - boss2Phi p₂) := by
  have hq_box : ∀ p ∈ disk 1, |(boss2Phi p).1| ≤ 2 ∧ |(boss2Phi p).2| ≤ 2 := by
    intro p hp
    have hnorm : ‖p‖ ≤ 1 := (norm_le_euclNorm p).trans ((mem_disk_iff_euclNorm zero_le_one).1 hp)
    have hp1 : |p.1| ≤ 1 := (abs_fst_le_norm p).trans hnorm
    have hp2 : |p.2| ≤ 1 := (abs_snd_le_norm p).trans hnorm
    have hp2sq : p.2 ^ 2 ≤ 1 := by rw [← sq_abs p.2]; nlinarith [abs_nonneg p.2]
    set u := p.1 + (1 / 5 : ℝ) * p.2 ^ 2
    have hu : |u| ≤ 6 / 5 := by
      calc |u| ≤ |p.1| + |(1 / 5 : ℝ) * p.2 ^ 2| := abs_add_le _ _
        _ = |p.1| + (1 / 5 : ℝ) * p.2 ^ 2 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), abs_of_nonneg (sq_nonneg p.2)]
        _ ≤ 1 + 1 / 5 := by linarith
        _ = 6 / 5 := by norm_num
    have husq : u ^ 2 ≤ 36 / 25 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
    have hv : |p.2 + (3 / 20 : ℝ) * u ^ 2| ≤ 2 := by
      calc |p.2 + (3 / 20 : ℝ) * u ^ 2|
          ≤ |p.2| + |(3 / 20 : ℝ) * u ^ 2| := abs_add_le _ _
        _ = |p.2| + (3 / 20 : ℝ) * u ^ 2 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20), abs_of_nonneg (sq_nonneg u)]
        _ ≤ 1 + (3 / 20 : ℝ) * (36 / 25) := by linarith
        _ ≤ 2 := by norm_num
    exact ⟨by dsimp [boss2Phi]; linarith, hv⟩
  set q₁ := boss2Phi p₁
  set q₂ := boss2Phi p₂
  obtain ⟨hq11, hq12⟩ := hq_box p₁ hp₁
  obtain ⟨hq21, hq22⟩ := hq_box p₂ hp₂
  have hd1 : |q₁.1 - q₂.1| ≤ ‖q₁ - q₂‖ := abs_fst_le_norm (q₁ - q₂)
  have hd2 : |q₁.2 - q₂.2| ≤ ‖q₁ - q₂‖ := abs_snd_le_norm (q₁ - q₂)
  set y₁ := q₁.2 - (3 / 20 : ℝ) * q₁.1 ^ 2
  set y₂ := q₂.2 - (3 / 20 : ℝ) * q₂.1 ^ 2
  have hy1 : |y₁| ≤ 3 := by
    have hsq : q₁.1 ^ 2 ≤ 4 := by rw [← sq_abs q₁.1]; nlinarith [abs_nonneg q₁.1]
    calc |y₁| ≤ |q₁.2| + |(3 / 20 : ℝ) * q₁.1 ^ 2| := abs_sub _ _
      _ = |q₁.2| + (3 / 20 : ℝ) * q₁.1 ^ 2 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20), abs_of_nonneg (sq_nonneg q₁.1)]
      _ ≤ 2 + (3 / 20 : ℝ) * 4 := by linarith
      _ ≤ 3 := by norm_num
  have hy2 : |y₂| ≤ 3 := by
    have hsq : q₂.1 ^ 2 ≤ 4 := by rw [← sq_abs q₂.1]; nlinarith [abs_nonneg q₂.1]
    calc |y₂| ≤ |q₂.2| + |(3 / 20 : ℝ) * q₂.1 ^ 2| := abs_sub _ _
      _ = |q₂.2| + (3 / 20 : ℝ) * q₂.1 ^ 2 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20), abs_of_nonneg (sq_nonneg q₂.1)]
      _ ≤ 2 + (3 / 20 : ℝ) * 4 := by linarith
      _ ≤ 3 := by norm_num
  have hy_diff : |y₁ - y₂| ≤ 2 * ‖q₁ - q₂‖ := by
    have hsplit : y₁ - y₂ = (q₁.2 - q₂.2) - (3 / 20 : ℝ) * ((q₁.1 + q₂.1) * (q₁.1 - q₂.1)) := by
      dsimp [y₁, y₂]; ring
    rw [hsplit]
    have hsum : |q₁.1 + q₂.1| ≤ 4 := (abs_add_le _ _).trans (by linarith)
    calc |(q₁.2 - q₂.2) - (3 / 20 : ℝ) * ((q₁.1 + q₂.1) * (q₁.1 - q₂.1))|
        ≤ |q₁.2 - q₂.2| + (3 / 20 : ℝ) * (|q₁.1 + q₂.1| * |q₁.1 - q₂.1|) := by
          have := abs_sub (q₁.2 - q₂.2) ((3 / 20 : ℝ) * ((q₁.1 + q₂.1) * (q₁.1 - q₂.1)))
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20)] at this
          exact this
      _ ≤ ‖q₁ - q₂‖ + (3 / 20 : ℝ) * (4 * ‖q₁ - q₂‖) := by
          have hmul : |q₁.1 + q₂.1| * |q₁.1 - q₂.1| ≤ 4 * ‖q₁ - q₂‖ :=
            mul_le_mul hsum hd1 (abs_nonneg _) (by norm_num)
          linarith
      _ ≤ 2 * ‖q₁ - q₂‖ := by linarith [norm_nonneg (q₁ - q₂)]
  have hx_diff : |(q₁.1 - (1 / 5 : ℝ) * y₁ ^ 2) - (q₂.1 - (1 / 5 : ℝ) * y₂ ^ 2)| ≤ 5 * ‖q₁ - q₂‖ := by
    have hsplit : (q₁.1 - (1 / 5 : ℝ) * y₁ ^ 2) - (q₂.1 - (1 / 5 : ℝ) * y₂ ^ 2) =
        (q₁.1 - q₂.1) - (1 / 5 : ℝ) * ((y₁ + y₂) * (y₁ - y₂)) := by ring
    rw [hsplit]
    have hsum : |y₁ + y₂| ≤ 6 := (abs_add_le _ _).trans (by linarith)
    calc |(q₁.1 - q₂.1) - (1 / 5 : ℝ) * ((y₁ + y₂) * (y₁ - y₂))|
        ≤ |q₁.1 - q₂.1| + (1 / 5 : ℝ) * (|y₁ + y₂| * |y₁ - y₂|) := by
          have := abs_sub (q₁.1 - q₂.1) ((1 / 5 : ℝ) * ((y₁ + y₂) * (y₁ - y₂)))
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at this
          exact this
      _ ≤ ‖q₁ - q₂‖ + (1 / 5 : ℝ) * (6 * (2 * ‖q₁ - q₂‖)) := by
          have hmul : |y₁ + y₂| * |y₁ - y₂| ≤ 6 * (2 * ‖q₁ - q₂‖) :=
            mul_le_mul hsum hy_diff (abs_nonneg _) (by norm_num)
          linarith
      _ ≤ 5 * ‖q₁ - q₂‖ := by linarith [norm_nonneg (q₁ - q₂)]
  have hnorm_inv : ‖p₁ - p₂‖ ≤ 5 * ‖q₁ - q₂‖ := by
    have hp1_eq : p₁ = boss2PhiInv q₁ := (boss2Phi_leftInv p₁).symm
    have hp2_eq : p₂ = boss2PhiInv q₂ := (boss2Phi_leftInv p₂).symm
    rw [hp1_eq, hp2_eq, norm_pt_eq]
    exact max_le hx_diff (hy_diff.trans (by linarith [norm_nonneg (q₁ - q₂)]))
  calc euclNorm (p₁ - p₂) ≤ 2 * ‖p₁ - p₂‖ := euclNorm_le_two_mul_norm _
    _ ≤ 10 * ‖q₁ - q₂‖ := by linarith
    _ ≤ 10 * euclNorm (q₁ - q₂) := mul_le_mul_of_nonneg_left (norm_le_euclNorm _) (by norm_num)

/-- **Corollary 4.2(1c) — Infinite `p`-variation for EVERY `p > 0`:**
For every `p > 0` and every `M : ℝ`, there exists a strictly increasing partition of `[0, ∞)`
whose `p`-variation sum along `boss2Spiral` exceeds `M`. -/
theorem boss2Spiral_infinite_p_variation :
    ∀ p : ℝ, 0 < p → ∀ M : ℝ,
      ∃ (N : ℕ) (t : Fin (N + 1) → ℝ),
        (∀ i, 0 ≤ t i) ∧
        StrictMono t ∧
        M < ∑ i : Fin N, (euclNorm (boss2Spiral (t i.succ) - boss2Spiral (t i.castSucc))) ^ p := by
  intro p hp M
  obtain ⟨K, hKp⟩ := exists_nat_ge p
  have hK1 : 1 ≤ max K 1 := le_max_right K 1
  set K' : ℕ := max K 1
  have hK'_pos : (0 : ℝ) < (K' : ℝ) := by positivity
  have hp_le_K' : p ≤ (K' : ℝ) := hKp.trans (by exact_mod_cast le_max_left K 1)
  -- Key elementary bound: `(ln x)^p ≤ K'^K' * x` for all `x ≥ e`.
  have hlog_pow : ∀ x : ℝ, Real.exp 1 ≤ x → (Real.log x) ^ p ≤ (K' : ℝ) ^ K' * x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog_ge1 : 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1) hx
      rwa [Real.log_exp] at this
    have hlog_le : Real.log x ≤ (K' : ℝ) * x ^ ((K' : ℝ)⁻¹) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((K' : ℝ)⁻¹))
      rw [Real.log_rpow hx_pos] at h1
      have h2 : (K' : ℝ)⁻¹ * Real.log x ≤ x ^ ((K' : ℝ)⁻¹) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hK'_pos)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hK'_pos), one_mul] at h3
      exact h3
    calc (Real.log x) ^ p
        ≤ (Real.log x) ^ (K' : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog_ge1 hp_le_K'
      _ = (Real.log x) ^ K' := Real.rpow_natCast _ K'
      _ ≤ ((K' : ℝ) * x ^ ((K' : ℝ)⁻¹)) ^ K' :=
          pow_le_pow_left₀ (by linarith) hlog_le K'
      _ = (K' : ℝ) ^ K' * (x ^ ((K' : ℝ)⁻¹)) ^ K' := mul_pow _ _ _
      _ = (K' : ℝ) ^ K' * x := by
          rw [← Real.rpow_natCast (x ^ ((K' : ℝ)⁻¹)) K', ← Real.rpow_mul (le_of_lt hx_pos),
              inv_mul_cancel₀ (ne_of_gt hK'_pos), Real.rpow_one]
  -- Pick `N : ℕ` so that the harmonic comparison exceeds `M`.
  set C : ℝ := (1 / 5 : ℝ) ^ p / (8 * (K' : ℝ) ^ K')
  have hC_pos : 0 < C := by positivity
  have htend := (Filter.Tendsto.const_mul_atTop hC_pos Real.tendsto_sum_range_one_div_nat_succ_atTop)
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.1 htend (M + 1)).exists
  let t : Fin (N + 1) → ℝ := fun i => (i : ℕ) * Real.pi
  refine ⟨N, t, fun i => by dsimp [t]; positivity, fun i j hij => ?_, ?_⟩
  · dsimp [t]
    have hlt : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.2 hij
    exact mul_lt_mul_of_pos_right hlt Real.pi_pos
  -- Lower-bound each step `k` on the opposite-ray partition `t_k = k * π`.
  have hstep : ∀ i : Fin N,
      C * (1 / ((i : ℕ) + 1 : ℝ)) ≤
        (euclNorm (boss2Spiral (t i.succ) - boss2Spiral (t i.castSucc))) ^ p := by
    intro i
    set k : ℕ := i.1
    have h1 : 0 ≤ t i.castSucc := by dsimp [t]; positivity
    have h2 : 0 ≤ t i.succ := by dsimp [t]; positivity
    have hg1_pos : 0 < boss2LogG (t i.castSucc) := boss2LogG_pos h1
    have hg2_pos : 0 < boss2LogG (t i.succ) := boss2LogG_pos h2
    have hg1_le1 : boss2LogG (t i.castSucc) ≤ 1 := le_of_lt (inv_lt_one_of_one_lt₀ (log_add_three_gt_one h1))
    have hg2_le1 : boss2LogG (t i.succ) ≤ 1 := le_of_lt (inv_lt_one_of_one_lt₀ (log_add_three_gt_one h2))
    have hp1 : boss2LogG (t i.castSucc) • e_r (t i.castSucc) ∈ disk 1 :=
      mem_disk_polar (le_of_lt hg1_pos) hg1_le1 _
    have hp2 : boss2LogG (t i.succ) • e_r (t i.succ) ∈ disk 1 :=
      mem_disk_polar (le_of_lt hg2_pos) hg2_le1 _
    -- Opposite rays: `e_r ((k + 1) π) = -e_r (k π)`.
    have hopp : e_r (t i.succ) = -e_r (t i.castSucc) := by
      have harg : t i.succ = t i.castSucc + Real.pi := by
        dsimp [t]; push_cast; ring
      rw [harg]
      apply Prod.ext
      · change Real.cos (t i.castSucc + Real.pi) = -Real.cos (t i.castSucc)
        exact Real.cos_add_pi _
      · change Real.sin (t i.castSucc + Real.pi) = -Real.sin (t i.castSucc)
        exact Real.sin_add_pi _
    have hpol_norm : euclNorm (boss2LogG (t i.succ) • e_r (t i.succ) - boss2LogG (t i.castSucc) • e_r (t i.castSucc)) =
        boss2LogG (t i.succ) + boss2LogG (t i.castSucc) := by
      rw [hopp, smul_neg, ← neg_add', show -(boss2LogG (t i.succ) • e_r (t i.castSucc) +
          boss2LogG (t i.castSucc) • e_r (t i.castSucc)) =
          (-(boss2LogG (t i.succ) + boss2LogG (t i.castSucc))) • e_r (t i.castSucc) by
        rw [← add_smul, neg_smul]]
      unfold euclNorm e_r
      simp only [Prod.smul_mk, smul_eq_mul, neg_mul, neg_sq]
      have hsq : ((boss2LogG (t i.succ) + boss2LogG (t i.castSucc)) * Real.cos (t i.castSucc)) ^ 2 +
          ((boss2LogG (t i.succ) + boss2LogG (t i.castSucc)) * Real.sin (t i.castSucc)) ^ 2 =
          (boss2LogG (t i.succ) + boss2LogG (t i.castSucc)) ^ 2 := by
        calc _ = (boss2LogG (t i.succ) + boss2LogG (t i.castSucc)) ^ 2 *
                  (Real.cos (t i.castSucc) ^ 2 + Real.sin (t i.castSucc) ^ 2) := by ring
          _ = (boss2LogG (t i.succ) + boss2LogG (t i.castSucc)) ^ 2 := by
                rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsq, Real.sqrt_sq (by linarith)]
    have hg_mono : boss2LogG (t i.succ) ≤ boss2LogG (t i.castSucc) := by
      refine le_of_lt (boss2LogG_strictAnti h1 h2 ?_)
      dsimp [t]; push_cast; linarith [Real.pi_pos]
    have hlip := boss2PhiInv_lipschitz_on_disk1 hp2 hp1
    have hdist_ge : (1 / 5 : ℝ) * boss2LogG (t i.succ) ≤
        euclNorm (boss2Spiral (t i.succ) - boss2Spiral (t i.castSucc)) := by
      dsimp [boss2Spiral]
      linarith
    have hx_ge_e : Real.exp 1 ≤ t i.succ + 3 := by
      have he := Real.exp_one_lt_d9
      linarith
    have hx_le : t i.succ + 3 ≤ 8 * ((k : ℝ) + 1) := by
      have ht_eq : t i.succ = ((k : ℝ) + 1) * Real.pi := by dsimp [t, k]; push_cast; ring
      rw [ht_eq]
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hlog_pos : 0 < Real.log (t i.succ + 3) := lt_trans zero_lt_one (log_add_three_gt_one h2)
    have hlog_bound : (Real.log (t i.succ + 3)) ^ p ≤ 8 * (K' : ℝ) ^ K' * ((k : ℝ) + 1) := by
      calc (Real.log (t i.succ + 3)) ^ p
          ≤ (K' : ℝ) ^ K' * (t i.succ + 3) := hlog_pow _ hx_ge_e
        _ ≤ (K' : ℝ) ^ K' * (8 * ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hx_le (by positivity)
        _ = 8 * (K' : ℝ) ^ K' * ((k : ℝ) + 1) := by ring
    have hrpow_ge : C * (1 / ((k : ℝ) + 1)) ≤ ((1 / 5 : ℝ) * boss2LogG (t i.succ)) ^ p := by
      rw [Real.mul_rpow (by norm_num) (le_of_lt hg2_pos)]
      unfold boss2LogG
      rw [Real.inv_rpow (le_of_lt hlog_pos), ← div_eq_mul_inv]
      calc C * (1 / ((k : ℝ) + 1))
          = (1 / 5 : ℝ) ^ p / (8 * (K' : ℝ) ^ K' * ((k : ℝ) + 1)) := by
              dsimp only [C]; rw [div_mul_div_comm, mul_one]
        _ ≤ (1 / 5 : ℝ) ^ p / (Real.log (t i.succ + 3)) ^ p :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlog_pos p) hlog_bound
    exact hrpow_ge.trans (Real.rpow_le_rpow (by positivity) hdist_ge (le_of_lt hp))
  -- Compare with the harmonic sum of length `N`.
  have hsum_eq : ∑ i : Fin N, C * (1 / ((i : ℕ) + 1 : ℝ)) =
      C * ∑ i ∈ Finset.range N, (1 / (i + 1) : ℝ) := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => (1 / (i + 1) : ℝ)) N]
  have hsum_le : ∑ i : Fin N, C * (1 / ((i : ℕ) + 1 : ℝ)) ≤
      ∑ i : Fin N, (euclNorm (boss2Spiral (t i.succ) - boss2Spiral (t i.castSucc))) ^ p :=
    Finset.sum_le_sum (fun i _ => hstep i)
  linarith

/-- **Corollary 4.2(2) strengthened — Infinitely many geometrically distinct side lengths:**
The warped logarithmic spiral arm `boss2Spiral` admits non-degenerate inscribed squares of
infinitely many distinct `ℓ^∞`-side lengths (ruling out any ambiguity from cyclic vertex permutations). -/
theorem boss2Spiral_infinite_side_lengths :
    Set.Infinite { s : ℝ | ∃ Q : Quad,
      (∀ k, ∃ θ ≥ (0 : ℝ), Q k = boss2Spiral θ) ∧ IsNondegSquare Q ∧ s = ‖Q 1 - Q 0‖ } := by
  -- Reuse the exact determinant lower bound from `boss2_det_asymptotic`.
  have hball := (Metric.tendsto_nhdsWithin_nhds.1 boss2_det_asymptotic) (7 / 20 : ℝ) (by norm_num)
  obtain ⟨r₁, hr₁_pos, hr₁_prop⟩ := hball
  have hdet_lower : ∀ r ∈ Set.Ioo (0 : ℝ) r₁,
      (7 / 20 : ℝ) * r ≤ |(squareMatrix (fun k =>
        boss2DPhi (boss2PhiInv (r • boss2Q0 k))
          (e_θ (argPt (boss2PhiInv (r • boss2Q0 k)))))).det| := by
    intro r hr
    have hdist : dist r 0 < r₁ := by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2
    have hlt := hr₁_prop hr.1 hdist
    rw [Real.dist_eq] at hlt
    have h1 : (squareMatrix (fun k =>
        boss2DPhi (boss2PhiInv (r • boss2Q0 k))
          (e_θ (argPt (boss2PhiInv (r • boss2Q0 k)))))).det / r ≤ -7 / 20 := by
      have := (abs_lt.1 hlt).2; linarith
    have h2 : (7 / 20 : ℝ) ≤ |(squareMatrix (fun k =>
        boss2DPhi (boss2PhiInv (r • boss2Q0 k))
          (e_θ (argPt (boss2PhiInv (r • boss2Q0 k)))))).det / r| := by
      rw [abs_of_neg (by linarith)]; linarith
    rw [abs_div, abs_of_pos hr.1, le_div_iff₀ hr.1] at h2
    exact h2
  have hex_eps : ∀ ε > 0, ∃ s ∈ { s : ℝ | ∃ Q : Quad,
      (∀ k, ∃ θ ≥ (0 : ℝ), Q k = boss2Spiral θ) ∧ IsNondegSquare Q ∧ s = ‖Q 1 - Q 0‖ },
      0 < s ∧ s < ε := by
    intro ε hε
    obtain ⟨θ, hθ, hFQ, hpos, hlt⟩ := theorem_boss2_spiral_caseB
      (R_dom := 1) (K₁ := 2) (K₂ := 5) zero_lt_one (by norm_num) (by norm_num)
      (fun p _ => boss2Phi_rightInv p) boss2PhiInv_zero hasFDerivAt_boss2PhiInv_zero
      hasFDerivAt_boss2Phi boss2DPhi_bounds_on_disk1.1 boss2DPhi_bounds_on_disk1.2
      (fun θ hθ => hasDerivAt_boss2LogG hθ) (fun θ hθ => boss2LogG_pos hθ)
      boss2LogG_strictAnti boss2LogG_tendsto boss2LogGDeriv_anti boss2LogG_gap_o_r3
      boss2Q0 boss2Q0_isNondegSquare.1 boss2Q0_isNondegSquare.2 boss2Q0_ne_zero
      (by norm_num : (0 : ℝ) < 7 / 20) hr₁_pos hdet_lower ε hε
    let Q : Quad := fun k => boss2Spiral (θ k)
    have hpos' : 0 < ‖Q 1 - Q 0‖ := hpos
    refine ⟨‖Q 1 - Q 0‖, ⟨Q, fun k => ⟨θ k, hθ k, rfl⟩, ⟨hFQ, fun heq => by
      have : ‖Q 1 - Q 0‖ = 0 := by simp [heq]
      linarith⟩, rfl⟩, hpos', hlt⟩
  set S : Set ℝ := { s : ℝ | ∃ Q : Quad,
    (∀ k, ∃ θ ≥ (0 : ℝ), Q k = boss2Spiral θ) ∧ IsNondegSquare Q ∧ s = ‖Q 1 - Q 0‖ }
  intro hfin
  by_cases hne : S.Nonempty
  · obtain ⟨m, hmS, hm_min⟩ := hfin.exists_minimal (α := ℝ) hne
    rcases hmS with ⟨Qm, _, hQnd, rfl⟩
    have hm_pos : 0 < ‖Qm 1 - Qm 0‖ := norm_pos_iff.2 (sub_ne_zero.2 hQnd.2.symm)
    obtain ⟨s', hs'S, _, hs'_lt⟩ := hex_eps ‖Qm 1 - Qm 0‖ hm_pos
    have := hm_min hs'S (le_of_lt hs'_lt)
    linarith
  · obtain ⟨s', hs'S, _, _⟩ := hex_eps 1 zero_lt_one
    exact hne ⟨s', hs'S⟩

/-- **Corollary 4.2(1d) — Divergence of the exact Liouville 1-form integral (strictly outside
Asano–Ike Theorem 1.1, `arXiv:2412.21057`):**
Along `boss2Spiral`, the Liouville action integral `∫₀ᵀ ½ (u v' - v u') dθ` diverges to `+∞`
as `T → +∞`, so no continuous Legendrian lift exists at the origin. -/
theorem boss2Spiral_liouville_diverges :
    Filter.Tendsto
      (fun T : ℝ => ∫ θ in (0 : ℝ)..T,
        (1 / 2 : ℝ) * ((boss2Spiral θ).1 * deriv (fun t => (boss2Spiral t).2) θ -
                       (boss2Spiral θ).2 * deriv (fun t => (boss2Spiral t).1) θ))
      Filter.atTop Filter.atTop := by
  let x : ℝ → ℝ := fun θ => boss2LogG θ * Real.cos θ
  let y : ℝ → ℝ := fun θ => boss2LogG θ * Real.sin θ
  let x' : ℝ → ℝ := fun θ => boss2LogGDeriv θ * Real.cos θ - boss2LogG θ * Real.sin θ
  let y' : ℝ → ℝ := fun θ => boss2LogGDeriv θ * Real.sin θ + boss2LogG θ * Real.cos θ
  let u : ℝ → ℝ := fun θ => x θ + (1 / 5 : ℝ) * (y θ) ^ 2
  let v : ℝ → ℝ := fun θ => y θ + (3 / 20 : ℝ) * (u θ) ^ 2
  let u' : ℝ → ℝ := fun θ => x' θ + (2 / 5 : ℝ) * y θ * y' θ
  let v' : ℝ → ℝ := fun θ => y' θ + (3 / 10 : ℝ) * u θ * u' θ
  let H : ℝ → ℝ := fun θ => (1 / 40 : ℝ) * (u θ) ^ 3 - (1 / 30 : ℝ) * (y θ) ^ 3
  let H' : ℝ → ℝ := fun θ => (3 / 40 : ℝ) * (u θ) ^ 2 * u' θ - (1 / 10 : ℝ) * (y θ) ^ 2 * y' θ
  have hfst_eq : (fun θ => (boss2Spiral θ).1) = u := by
    funext θ; rfl
  have hsnd_eq : (fun θ => (boss2Spiral θ).2) = v := by
    funext θ; rfl
  have hx_deriv : ∀ θ ≥ (0 : ℝ), HasDerivAt x (x' θ) θ := by
    intro θ hθ
    have h := (hasDerivAt_boss2LogG hθ).mul (Real.hasDerivAt_cos θ)
    convert h using 1
    dsimp only [x']; ring
  have hy_deriv : ∀ θ ≥ (0 : ℝ), HasDerivAt y (y' θ) θ := by
    intro θ hθ
    exact (hasDerivAt_boss2LogG hθ).mul (Real.hasDerivAt_sin θ)
  have hu_deriv : ∀ θ ≥ (0 : ℝ), HasDerivAt u (u' θ) θ := by
    intro θ hθ
    have h := (hx_deriv θ hθ).add (((hy_deriv θ hθ).pow 2).const_mul (1 / 5 : ℝ))
    convert h using 1
    dsimp only [u']; ring
  have hv_deriv : ∀ θ ≥ (0 : ℝ), HasDerivAt v (v' θ) θ := by
    intro θ hθ
    have h := (hy_deriv θ hθ).add (((hu_deriv θ hθ).pow 2).const_mul (3 / 20 : ℝ))
    convert h using 1
    dsimp only [v']; ring
  have hH_deriv : ∀ θ ≥ (0 : ℝ), HasDerivAt H (H' θ) θ := by
    intro θ hθ
    have h1 := ((hu_deriv θ hθ).pow 3).const_mul (1 / 40 : ℝ)
    have h2 := ((hy_deriv θ hθ).pow 3).const_mul (1 / 30 : ℝ)
    have h := h1.sub h2
    convert h using 1
    dsimp only [H']; ring
  -- Exact pullback identity: `½(u v' - v u') = ½ g(θ)² + H'(θ)`.
  have hpullback : ∀ θ : ℝ,
      (1 / 2 : ℝ) * (u θ * v' θ - v θ * u' θ) = (1 / 2 : ℝ) * (boss2LogG θ) ^ 2 + H' θ := by
    intro θ
    have h1 : (1 / 2 : ℝ) * (u θ * v' θ - v θ * u' θ) - H' θ =
        (1 / 2 : ℝ) * (x θ * y' θ - y θ * x' θ) := by
      dsimp only [u, v, u', v', H']; ring
    have h2 : (1 / 2 : ℝ) * (x θ * y' θ - y θ * x' θ) = (1 / 2 : ℝ) * (boss2LogG θ) ^ 2 := by
      dsimp only [x, y, x', y']
      calc (1 / 2 : ℝ) * (boss2LogG θ * Real.cos θ * (boss2LogGDeriv θ * Real.sin θ + boss2LogG θ * Real.cos θ) -
              boss2LogG θ * Real.sin θ * (boss2LogGDeriv θ * Real.cos θ - boss2LogG θ * Real.sin θ))
          = (1 / 2 : ℝ) * (boss2LogG θ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = (1 / 2 : ℝ) * (boss2LogG θ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    linarith
  -- Elementary lower bound `(1 / 8) * (θ + 3)⁻¹ ≤ (1 / 2) * (boss2LogG θ)²` for `θ ≥ 0`.
  have hg2_lower : ∀ θ ≥ (0 : ℝ), (1 / 8 : ℝ) * (θ + 3)⁻¹ ≤ (1 / 2 : ℝ) * (boss2LogG θ) ^ 2 := by
    intro θ hθ
    have hpos : 0 < θ + 3 := by linarith
    have hsq_pos : 0 < Real.sqrt (θ + 3) := Real.sqrt_pos.2 hpos
    have hlog_pos : 0 < Real.log (θ + 3) := lt_trans zero_lt_one (log_add_three_gt_one hθ)
    have hlog_sq_le : (Real.log (θ + 3)) ^ 2 ≤ 4 * (θ + 3) := by
      have h1 : Real.log (Real.sqrt (θ + 3)) ≤ Real.sqrt (θ + 3) - 1 :=
        Real.log_le_sub_one_of_pos hsq_pos
      have h2 : Real.log (θ + 3) = 2 * Real.log (Real.sqrt (θ + 3)) := by
        rw [Real.log_sqrt (le_of_lt hpos)]; ring
      have h3 : Real.log (θ + 3) ≤ 2 * Real.sqrt (θ + 3) := by linarith
      calc (Real.log (θ + 3)) ^ 2
          ≤ (2 * Real.sqrt (θ + 3)) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hlog_pos) h3 2
        _ = 4 * (Real.sqrt (θ + 3)) ^ 2 := by ring
        _ = 4 * (θ + 3) := by rw [Real.sq_sqrt (le_of_lt hpos)]
    unfold boss2LogG
    rw [inv_pow]
    have hinv : (4 * (θ + 3))⁻¹ ≤ ((Real.log (θ + 3)) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hlog_pos) hlog_sq_le
    have hrew : (1 / 8 : ℝ) * (θ + 3)⁻¹ = (1 / 2 : ℝ) * (4 * (θ + 3))⁻¹ := by
      rw [mul_inv]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  -- Uniform bound `|H θ| ≤ 1` for all `θ ≥ 0`.
  have hH_bound : ∀ θ ≥ (0 : ℝ), |H θ| ≤ 1 := by
    intro θ hθ
    have hg_pos : 0 < boss2LogG θ := boss2LogG_pos hθ
    have hg_le1 : boss2LogG θ ≤ 1 := le_of_lt (inv_lt_one_of_one_lt₀ (log_add_three_gt_one hθ))
    have hx_le : |x θ| ≤ 1 := by
      dsimp only [x]; rw [abs_mul, abs_of_pos hg_pos]
      calc boss2LogG θ * |Real.cos θ| ≤ 1 * 1 := mul_le_mul hg_le1 (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one
        _ = 1 := mul_one _
    have hy_le : |y θ| ≤ 1 := by
      dsimp only [y]; rw [abs_mul, abs_of_pos hg_pos]
      calc boss2LogG θ * |Real.sin θ| ≤ 1 * 1 := mul_le_mul hg_le1 (Real.abs_sin_le_one θ) (abs_nonneg _) zero_le_one
        _ = 1 := mul_one _
    have hu_le : |u θ| ≤ 6 / 5 := by
      dsimp only [u]
      have hy2 : |(y θ) ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy_le
      have hterm : |(1 / 5 : ℝ) * (y θ) ^ 2| = (1 / 5 : ℝ) * |(y θ) ^ 2| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
      calc |x θ + (1 / 5 : ℝ) * (y θ) ^ 2|
          ≤ |x θ| + |(1 / 5 : ℝ) * (y θ) ^ 2| := abs_add_le _ _
        _ = |x θ| + (1 / 5 : ℝ) * |(y θ) ^ 2| := by rw [hterm]
        _ ≤ 1 + (1 / 5 : ℝ) * 1 := by linarith
        _ = 6 / 5 := by norm_num
    have hu3 : |(u θ) ^ 3| ≤ (6 / 5 : ℝ) ^ 3 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le 3
    have hy3 : |(y θ) ^ 3| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy_le
    dsimp only [H]
    have ht1 : |(1 / 40 : ℝ) * (u θ) ^ 3| = (1 / 40 : ℝ) * |(u θ) ^ 3| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)]
    have ht2 : |(1 / 30 : ℝ) * (y θ) ^ 3| = (1 / 30 : ℝ) * |(y θ) ^ 3| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 30)]
    calc |(1 / 40 : ℝ) * (u θ) ^ 3 - (1 / 30 : ℝ) * (y θ) ^ 3|
        ≤ |(1 / 40 : ℝ) * (u θ) ^ 3| + |(1 / 30 : ℝ) * (y θ) ^ 3| := abs_sub _ _
      _ = (1 / 40 : ℝ) * |(u θ) ^ 3| + (1 / 30 : ℝ) * |(y θ) ^ 3| := by rw [ht1, ht2]
      _ ≤ (1 / 40 : ℝ) * (6 / 5 : ℝ) ^ 3 + (1 / 30 : ℝ) * 1 := by linarith
      _ ≤ 1 := by norm_num
  -- Continuity of `g, g', x, y, x', y', u, v, u', v', H'` on `[0, ∞)`.
  have hcont_g : ContinuousOn boss2LogG (Set.Ici (0 : ℝ)) :=
    fun θ hθ => (hasDerivAt_boss2LogG hθ).continuousAt.continuousWithinAt
  have hcont_g' : ContinuousOn boss2LogGDeriv (Set.Ici (0 : ℝ)) := by
    intro θ hθ
    have hpos : 0 < θ + 3 := by linarith [Set.mem_Ici.1 hθ]
    have hlog_pos : 0 < Real.log (θ + 3) := lt_trans zero_lt_one (log_add_three_gt_one hθ)
    have hden_ne : (θ + 3) * (Real.log (θ + 3)) ^ 2 ≠ 0 := by positivity
    have hadd_c : ContinuousAt (fun t : ℝ => t + 3) θ := (continuous_id.add continuous_const).continuousAt
    have hlog_c : ContinuousAt (fun t : ℝ => Real.log (t + 3)) θ :=
      (Real.continuousAt_log (ne_of_gt hpos)).comp (f := fun t : ℝ => t + 3) hadd_c
    have h1 : ContinuousAt (fun t : ℝ => (t + 3) * (Real.log (t + 3)) ^ 2) θ :=
      hadd_c.mul (hlog_c.pow 2)
    exact (h1.inv₀ hden_ne).neg.continuousWithinAt
  have hcont_x : ContinuousOn x (Set.Ici (0 : ℝ)) := hcont_g.mul Real.continuous_cos.continuousOn
  have hcont_y : ContinuousOn y (Set.Ici (0 : ℝ)) := hcont_g.mul Real.continuous_sin.continuousOn
  have hcont_x' : ContinuousOn x' (Set.Ici (0 : ℝ)) :=
    (hcont_g'.mul Real.continuous_cos.continuousOn).sub (hcont_g.mul Real.continuous_sin.continuousOn)
  have hcont_y' : ContinuousOn y' (Set.Ici (0 : ℝ)) :=
    (hcont_g'.mul Real.continuous_sin.continuousOn).add (hcont_g.mul Real.continuous_cos.continuousOn)
  have hcont_u : ContinuousOn u (Set.Ici (0 : ℝ)) :=
    hcont_x.add (continuousOn_const.mul (hcont_y.pow 2))
  have hcont_v : ContinuousOn v (Set.Ici (0 : ℝ)) :=
    hcont_y.add (continuousOn_const.mul (hcont_u.pow 2))
  have hcont_u' : ContinuousOn u' (Set.Ici (0 : ℝ)) :=
    hcont_x'.add ((continuousOn_const.mul hcont_y).mul hcont_y')
  have hcont_v' : ContinuousOn v' (Set.Ici (0 : ℝ)) :=
    hcont_y'.add ((continuousOn_const.mul hcont_u).mul hcont_u')
  have hcont_H' : ContinuousOn H' (Set.Ici (0 : ℝ)) :=
    ((continuousOn_const.mul (hcont_u.pow 2)).mul hcont_u').sub
      ((continuousOn_const.mul (hcont_y.pow 2)).mul hcont_y')
  have hcont_inv : ContinuousOn (fun θ : ℝ => (1 / 8 : ℝ) * (θ + 3)⁻¹) (Set.Ici (0 : ℝ)) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) ?_)
    intro θ hθ
    change θ + 3 ≠ 0
    linarith [Set.mem_Ici.1 hθ]
  -- Compare against `G T - G 0` where `G θ = (1 / 8) * log (θ + 3) + H θ`.
  let G : ℝ → ℝ := fun θ => (1 / 8 : ℝ) * Real.log (θ + 3) + H θ
  have hlower_ev : ∀ᶠ T in Filter.atTop,
      (1 / 8 : ℝ) * Real.log (T + 3) - 1 - G 0 ≤
        ∫ θ in (0 : ℝ)..T,
          (1 / 2 : ℝ) * ((boss2Spiral θ).1 * deriv (fun t => (boss2Spiral t).2) θ -
                         (boss2Spiral θ).2 * deriv (fun t => (boss2Spiral t).1) θ) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    have huIcc : Set.uIcc (0 : ℝ) T = Set.Icc (0 : ℝ) T := Set.uIcc_of_le hT
    have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Ici (0 : ℝ) := fun θ hθ => hθ.1
    have hcongr : ∫ θ in (0 : ℝ)..T,
          (1 / 2 : ℝ) * ((boss2Spiral θ).1 * deriv (fun t => (boss2Spiral t).2) θ -
                         (boss2Spiral θ).2 * deriv (fun t => (boss2Spiral t).1) θ) =
        ∫ θ in (0 : ℝ)..T, (1 / 2 : ℝ) * (u θ * v' θ - v θ * u' θ) := by
      refine intervalIntegral.integral_congr (fun θ hθ => ?_)
      rw [huIcc] at hθ
      rw [hfst_eq, hsnd_eq, (hv_deriv θ hθ.1).deriv, (hu_deriv θ hθ.1).deriv]
      rfl
    rw [hcongr]
    have hG_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt G ((1 / 8 : ℝ) * (θ + 3)⁻¹ + H' θ) θ := by
      intro θ hθ
      rw [huIcc] at hθ
      have hpos : 0 < θ + 3 := by linarith [hθ.1]
      have hlog : HasDerivAt (fun t : ℝ => Real.log (t + 3)) ((θ + 3)⁻¹) θ := by
        have h := ((hasDerivAt_id θ).add_const 3).log (ne_of_gt hpos)
        rw [one_div] at h
        exact h
      exact (hlog.const_mul (1 / 8 : ℝ)).add (hH_deriv θ hθ.1)
    have hint1 : IntervalIntegrable (fun θ => (1 / 8 : ℝ) * (θ + 3)⁻¹ + H' θ) volume 0 T :=
      ((hcont_inv.add hcont_H').mono (by rw [huIcc]; exact hsub)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun θ => (1 / 2 : ℝ) * (u θ * v' θ - v θ * u' θ)) volume 0 T :=
      ((continuousOn_const.mul ((hcont_u.mul hcont_v').sub (hcont_v.mul hcont_u'))).mono
        (by rw [huIcc]; exact hsub)).intervalIntegrable
    have hftc : ∫ θ in (0 : ℝ)..T, ((1 / 8 : ℝ) * (θ + 3)⁻¹ + H' θ) = G T - G 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint1
    have hmono : ∫ θ in (0 : ℝ)..T, ((1 / 8 : ℝ) * (θ + 3)⁻¹ + H' θ) ≤
        ∫ θ in (0 : ℝ)..T, (1 / 2 : ℝ) * (u θ * v' θ - v θ * u' θ) := by
      refine intervalIntegral.integral_mono_on hT hint1 hint2 (fun θ hθ => ?_)
      rw [hpullback θ]
      linarith [hg2_lower θ hθ.1]
    have hHT : -1 ≤ H T := (abs_le.1 (hH_bound T hT)).1
    dsimp only [G] at hftc ⊢
    linarith
  have htend_log : Filter.Tendsto (fun T : ℝ => (1 / 8 : ℝ) * Real.log (T + 3) - 1 - G 0)
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun T : ℝ => Real.log (T + 3)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_right _ 3 Filter.tendsto_id)
    have h2 : Filter.Tendsto (fun T : ℝ => (1 / 8 : ℝ) * Real.log (T + 3)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) h1
    have h3 : Filter.Tendsto (fun T : ℝ => (1 / 8 : ℝ) * Real.log (T + 3) + (-1 - G 0))
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ (-1 - G 0) h2
    convert h3 using 1; funext T; ring
  exact Filter.tendsto_atTop_mono' Filter.atTop hlower_ev htend_log

/-- **Corollary 4.2(2) strengthened — Infinitely many distinct EUCLIDEAN side lengths:**
The warped logarithmic spiral arm `boss2Spiral` admits non-degenerate inscribed squares of
infinitely many distinct Euclidean side lengths `‖Q 1 - Q 0‖₂`. -/
theorem boss2Spiral_infinite_eucl_side_lengths :
    Set.Infinite { s : ℝ | ∃ Q : Quad,
      (∀ k, ∃ θ ≥ (0 : ℝ), Q k = boss2Spiral θ) ∧ IsNondegSquare Q ∧ s = euclNorm (Q 1 - Q 0) } := by
  have hball := (Metric.tendsto_nhdsWithin_nhds.1 boss2_det_asymptotic) (7 / 20 : ℝ) (by norm_num)
  obtain ⟨r₁, hr₁_pos, hr₁_prop⟩ := hball
  have hdet_lower : ∀ r ∈ Set.Ioo (0 : ℝ) r₁,
      (7 / 20 : ℝ) * r ≤ |(squareMatrix (fun k =>
        boss2DPhi (boss2PhiInv (r • boss2Q0 k))
          (e_θ (argPt (boss2PhiInv (r • boss2Q0 k)))))).det| := by
    intro r hr
    have hdist : dist r 0 < r₁ := by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2
    have hlt := hr₁_prop hr.1 hdist
    rw [Real.dist_eq] at hlt
    have h1 : (squareMatrix (fun k =>
        boss2DPhi (boss2PhiInv (r • boss2Q0 k))
          (e_θ (argPt (boss2PhiInv (r • boss2Q0 k)))))).det / r ≤ -7 / 20 := by
      have := (abs_lt.1 hlt).2; linarith
    have h2 : (7 / 20 : ℝ) ≤ |(squareMatrix (fun k =>
        boss2DPhi (boss2PhiInv (r • boss2Q0 k))
          (e_θ (argPt (boss2PhiInv (r • boss2Q0 k)))))).det / r| := by
      rw [abs_of_neg (by linarith)]; linarith
    rw [abs_div, abs_of_pos hr.1, le_div_iff₀ hr.1] at h2
    exact h2
  set S : Set ℝ := { s : ℝ | ∃ Q : Quad,
    (∀ k, ∃ θ ≥ (0 : ℝ), Q k = boss2Spiral θ) ∧ IsNondegSquare Q ∧ s = euclNorm (Q 1 - Q 0) }
  have hex_eps : ∀ ε > 0, ∃ s ∈ S, 0 < s ∧ s < ε := by
    intro ε hε
    obtain ⟨θ, hθ, hFQ, hpos, hlt⟩ := theorem_boss2_spiral_caseB
      (R_dom := 1) (K₁ := 2) (K₂ := 5) zero_lt_one (by norm_num) (by norm_num)
      (fun p _ => boss2Phi_rightInv p) boss2PhiInv_zero hasFDerivAt_boss2PhiInv_zero
      hasFDerivAt_boss2Phi boss2DPhi_bounds_on_disk1.1 boss2DPhi_bounds_on_disk1.2
      (fun θ hθ => hasDerivAt_boss2LogG hθ) (fun θ hθ => boss2LogG_pos hθ)
      boss2LogG_strictAnti boss2LogG_tendsto boss2LogGDeriv_anti boss2LogG_gap_o_r3
      boss2Q0 boss2Q0_isNondegSquare.1 boss2Q0_isNondegSquare.2 boss2Q0_ne_zero
      (by norm_num : (0 : ℝ) < 7 / 20) hr₁_pos hdet_lower (ε / 2) (by linarith)
    let Q : Quad := fun k => boss2Spiral (θ k)
    have hpos' : 0 < ‖Q 1 - Q 0‖ := hpos
    have hlt' : ‖Q 1 - Q 0‖ < ε / 2 := hlt
    have heucl_pos : 0 < euclNorm (Q 1 - Q 0) := lt_of_lt_of_le hpos' (norm_le_euclNorm _)
    have heucl_lt : euclNorm (Q 1 - Q 0) < ε := by
      have h2 := euclNorm_le_two_mul_norm (Q 1 - Q 0)
      linarith
    refine ⟨euclNorm (Q 1 - Q 0), ⟨Q, fun k => ⟨θ k, hθ k, rfl⟩, ⟨hFQ, fun heq => by
      have : ‖Q 1 - Q 0‖ = 0 := by simp [heq]
      linarith⟩, rfl⟩, heucl_pos, heucl_lt⟩
  intro hfin
  by_cases hne : S.Nonempty
  · obtain ⟨m, hmS, hm_min⟩ := hfin.exists_minimal (α := ℝ) hne
    rcases hmS with ⟨Qm, _, hQnd, rfl⟩
    have hm_pos : 0 < euclNorm (Qm 1 - Qm 0) :=
      euclNorm_pos_of_ne_zero (sub_ne_zero.2 hQnd.2.symm)
    obtain ⟨s', hs'S, _, hs'_lt⟩ := hex_eps (euclNorm (Qm 1 - Qm 0)) hm_pos
    have := hm_min hs'S (le_of_lt hs'_lt)
    linarith
  · obtain ⟨s', hs'S, _, _⟩ := hex_eps 1 zero_lt_one
    exact hne ⟨s', hs'S⟩

/-- Second disjoint spiral arm radial profile `g₂(θ) = 1 / ln(θ + 3 + π)` for closing Boss #2
into an explicit zero-area Jordan curve. -/
noncomputable def boss2LogG2 (θ : ℝ) : ℝ := (Real.log (θ + 3 + Real.pi))⁻¹

lemma boss2LogG2_pos {θ : ℝ} (hθ : 0 ≤ θ) : 0 < boss2LogG2 θ := by
  unfold boss2LogG2
  have h1 : Real.exp 1 < θ + 3 + Real.pi := by linarith [Real.exp_one_lt_d9, Real.pi_pos]
  have hlog : 1 < Real.log (θ + 3 + Real.pi) := by
    have := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  exact inv_pos.2 (by linarith)

lemma boss2LogG2_strictAnti : StrictAntiOn boss2LogG2 (Set.Ici (0 : ℝ)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hpos1 : 0 < θ₁ + 3 + Real.pi := by linarith [Set.mem_Ici.1 hθ₁, Real.pi_pos]
  have hlog1 : 0 < Real.log (θ₁ + 3 + Real.pi) := inv_pos.1 (boss2LogG2_pos hθ₁)
  have hlog_lt : Real.log (θ₁ + 3 + Real.pi) < Real.log (θ₂ + 3 + Real.pi) :=
    Real.log_lt_log hpos1 (by linarith)
  exact inv_strictAnti₀ hlog1 hlog_lt

lemma boss2LogG2_tendsto : Filter.Tendsto boss2LogG2 Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun θ : ℝ => θ + (3 + Real.pi)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ (3 + Real.pi) Filter.tendsto_id
  have heq : boss2LogG2 = fun θ => (Real.log (θ + (3 + Real.pi)))⁻¹ := by
    funext θ; unfold boss2LogG2; ring_nf
  rw [heq]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp h1)

/-- Fundamental-domain parametrization on `[0, 3]` of the unwarped closed double logarithmic spiral:
- `u = 0`: origin `(0, 0)`,
- `u ∈ (0, 1]`: primary arm `σ₁(1/u - 1)`,
- `u ∈ [1, 2]`: connecting straight segment on the positive `x`-axis from `σ₁(0)` to `σ₂(0)`,
- `u ∈ [2, 3)`: disjoint secondary arm `σ₂(1/(3 - u) - 1)`,
- `u = 3`: origin `(0, 0)`. -/
noncomputable def boss2DoubleUnit (u : ℝ) : Pt :=
  if u ≤ 0 then 0
  else if u ≤ 1 then boss2LogG (u⁻¹ - 1) • e_r (u⁻¹ - 1)
  else if u ≤ 2 then ((2 - u) * boss2LogG 0 + (u - 1) * boss2LogG2 0, 0)
  else if u < 3 then boss2LogG2 ((3 - u)⁻¹ - 1) • e_r ((3 - u)⁻¹ - 1)
  else 0

/-- Explicit `3`-periodic warped double logarithmic spiral Jordan curve containing `boss2Spiral`. -/
noncomputable def boss2DoubleSpiral (t : ℝ) : Pt :=
  boss2Phi (boss2DoubleUnit (t - 3 * (⌊t / 3⌋ : ℝ)))

private lemma euclNorm_e_r (θ : ℝ) : euclNorm (e_r θ) = 1 := by
  unfold euclNorm e_r; rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma boss2DoubleUnit_continuousOn : ContinuousOn boss2DoubleUnit (Set.Ioo (0 : ℝ) 3) := by
  intro u₀ hu₀
  have hu0_pos : 0 < u₀ := hu₀.1
  have hu0_lt3 : u₀ < 3 := hu₀.2
  have hc1 : ContinuousOn (fun u : ℝ => boss2LogG (u⁻¹ - 1) • e_r (u⁻¹ - 1)) (Set.Ioo (0 : ℝ) (3 / 2)) := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    have hinv : ContinuousAt (fun x : ℝ => x⁻¹ - 1) u :=
      (continuousAt_inv₀ (ne_of_gt hu_pos)).sub continuousAt_const
    have harg_pos : 0 < (u⁻¹ - 1) + 3 := by
      have : 0 < u⁻¹ := inv_pos.2 hu_pos
      linarith
    have harg : ContinuousAt (fun x : ℝ => (x⁻¹ - 1) + 3) u :=
      hinv.add continuousAt_const
    have hlog : ContinuousAt (fun x : ℝ => boss2LogG (x⁻¹ - 1)) u := by
      have hpos_log : Real.log ((u⁻¹ - 1) + 3) ≠ 0 := by
        have : 1 < (u⁻¹ - 1) + 3 := by have : 0 < u⁻¹ := inv_pos.2 hu_pos; linarith
        exact ne_of_gt (Real.log_pos this)
      exact (harg.log (ne_of_gt harg_pos)).inv₀ hpos_log
    have her : ContinuousAt (fun x : ℝ => e_r (x⁻¹ - 1)) u :=
      (Real.continuous_cos.continuousAt.comp hinv).prodMk (Real.continuous_sin.continuousAt.comp hinv)
    exact (hlog.smul her).continuousWithinAt
  have hc2 : Continuous (fun u : ℝ => ((2 - u) * boss2LogG 0 + (u - 1) * boss2LogG2 0, (0 : ℝ))) := by
    fun_prop
  have hc3 : ContinuousOn (fun u : ℝ => boss2LogG2 ((3 - u)⁻¹ - 1) • e_r ((3 - u)⁻¹ - 1)) (Set.Ioo (3 / 2 : ℝ) 3) := by
    intro u hu
    have h3u_pos : 0 < 3 - u := by linarith [hu.2]
    have hsub : ContinuousAt (fun x : ℝ => 3 - x) u :=
      continuousAt_const.sub continuousAt_id
    have hinv : ContinuousAt (fun x : ℝ => (3 - x)⁻¹ - 1) u :=
      ((continuousAt_inv₀ (ne_of_gt h3u_pos)).comp hsub).sub continuousAt_const
    have harg_pos : 0 < ((3 - u)⁻¹ - 1) + 3 + Real.pi := by
      have : 0 < (3 - u)⁻¹ := inv_pos.2 h3u_pos
      linarith [Real.pi_pos]
    have harg : ContinuousAt (fun x : ℝ => ((3 - x)⁻¹ - 1) + 3 + Real.pi) u :=
      (hinv.add continuousAt_const).add continuousAt_const
    have hlog : ContinuousAt (fun x : ℝ => boss2LogG2 ((3 - x)⁻¹ - 1)) u := by
      have hpos_log : Real.log (((3 - u)⁻¹ - 1) + 3 + Real.pi) ≠ 0 := by
        have : 1 < ((3 - u)⁻¹ - 1) + 3 + Real.pi := by
          have : 0 < (3 - u)⁻¹ := inv_pos.2 h3u_pos; linarith [Real.pi_pos]
        exact ne_of_gt (Real.log_pos this)
      exact (harg.log (ne_of_gt harg_pos)).inv₀ hpos_log
    have her : ContinuousAt (fun x : ℝ => e_r ((3 - x)⁻¹ - 1)) u :=
      (Real.continuous_cos.continuousAt.comp hinv).prodMk (Real.continuous_sin.continuousAt.comp hinv)
    exact (hlog.smul her).continuousWithinAt
  -- Glue across `u₀ < 1`, `u₀ = 1`, `1 < u₀ < 2`, `u₀ = 2`, `2 < u₀ < 3`.
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h1 : u₀ < 1
  · have hca : ContinuousAt (fun u : ℝ => boss2LogG (u⁻¹ - 1) • e_r (u⁻¹ - 1)) u₀ :=
      (hc1 u₀ ⟨hu0_pos, by linarith⟩).continuousAt (Ioo_mem_nhds hu0_pos (by linarith))
    refine hca.congr ?_
    filter_upwards [Ioo_mem_nhds hu0_pos h1] with u hu
    simp only [boss2DoubleUnit, not_le.2 hu.1, le_of_lt hu.2, ite_false, ite_true]
  · by_cases h1e : u₀ = 1
    · subst h1e
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hca1 : ContinuousAt (fun u : ℝ => boss2LogG (u⁻¹ - 1) • e_r (u⁻¹ - 1)) 1 :=
        (hc1 1 ⟨by norm_num, by norm_num⟩).continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
      have hca2 : ContinuousAt (fun u : ℝ => ((2 - u) * boss2LogG 0 + (u - 1) * boss2LogG2 0, (0 : ℝ))) 1 :=
        hc2.continuousAt
      obtain ⟨δ₁, hδ₁, h1p⟩ := Metric.continuousAt_iff.1 hca1 ε hε
      obtain ⟨δ₂, hδ₂, h2p⟩ := Metric.continuousAt_iff.1 hca2 ε hε
      refine ⟨min (min δ₁ δ₂) (1 / 2), by positivity, fun u hu => ?_⟩
      have hu_half : |u - 1| < 1 / 2 := by
        rw [← Real.dist_eq]; exact lt_of_lt_of_le hu (min_le_right _ _)
      have hu_pos : 0 < u := by linarith [(abs_lt.1 hu_half).1]
      have hu_lt2 : u < 2 := by linarith [(abs_lt.1 hu_half).2]
      have hval1 : boss2DoubleUnit 1 = (boss2LogG 0, 0) := by
        simp only [boss2DoubleUnit, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ite_false, le_refl, ite_true]
        apply Prod.ext <;> simp [e_r]
      by_cases hule : u ≤ 1
      · have heq : boss2DoubleUnit u = boss2LogG (u⁻¹ - 1) • e_r (u⁻¹ - 1) := by
          simp only [boss2DoubleUnit, not_le.2 hu_pos, hule, ite_false, ite_true]
        have hval1' : boss2LogG ((1 : ℝ)⁻¹ - 1) • e_r ((1 : ℝ)⁻¹ - 1) = (boss2LogG 0, 0) := by
          apply Prod.ext <;> simp [e_r]
        rw [heq, hval1, ← hval1']
        exact h1p (lt_of_lt_of_le hu (le_trans (min_le_left _ _) (min_le_left _ _)))
      · have heq : boss2DoubleUnit u = ((2 - u) * boss2LogG 0 + (u - 1) * boss2LogG2 0, 0) := by
          simp only [boss2DoubleUnit, not_le.2 hu_pos, hule, le_of_lt hu_lt2, ite_false, ite_true]
        have hval1' : ((2 - (1 : ℝ)) * boss2LogG 0 + (1 - 1) * boss2LogG2 0, (0 : ℝ)) = (boss2LogG 0, 0) := by
          apply Prod.ext <;> dsimp only <;> ring
        rw [heq, hval1, ← hval1']
        exact h2p (lt_of_lt_of_le hu (le_trans (min_le_left _ _) (min_le_right _ _)))
    · have h1lt : 1 < u₀ := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h1e)
      by_cases h2 : u₀ < 2
      · refine hc2.continuousAt.congr ?_
        filter_upwards [Ioo_mem_nhds h1lt h2] with u hu
        simp only [boss2DoubleUnit, not_le.2 (by linarith [hu.1] : (0 : ℝ) < u),
          not_le.2 hu.1, le_of_lt hu.2, ite_false, ite_true]
      · by_cases h2e : u₀ = 2
        · subst h2e
          rw [Metric.continuousAt_iff]
          intro ε hε
          have hca2 : ContinuousAt (fun u : ℝ => ((2 - u) * boss2LogG 0 + (u - 1) * boss2LogG2 0, (0 : ℝ))) 2 :=
            hc2.continuousAt
          have hca3 : ContinuousAt (fun u : ℝ => boss2LogG2 ((3 - u)⁻¹ - 1) • e_r ((3 - u)⁻¹ - 1)) 2 :=
            (hc3 2 ⟨by norm_num, by norm_num⟩).continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))
          obtain ⟨δ₁, hδ₁, h1p⟩ := Metric.continuousAt_iff.1 hca2 ε hε
          obtain ⟨δ₂, hδ₂, h2p⟩ := Metric.continuousAt_iff.1 hca3 ε hε
          refine ⟨min (min δ₁ δ₂) (1 / 2), by positivity, fun u hu => ?_⟩
          have hu_half : |u - 2| < 1 / 2 := by
            rw [← Real.dist_eq]; exact lt_of_lt_of_le hu (min_le_right _ _)
          have hu_gt1 : 1 < u := by linarith [(abs_lt.1 hu_half).1]
          have hu_lt3 : u < 3 := by linarith [(abs_lt.1 hu_half).2]
          have hval2 : boss2DoubleUnit 2 = (boss2LogG2 0, 0) := by
            simp only [boss2DoubleUnit, show ¬ ((2 : ℝ) ≤ 0) by norm_num, show ¬ ((2 : ℝ) ≤ 1) by norm_num,
              ite_false, le_refl, ite_true]
            apply Prod.ext <;> dsimp only <;> ring
          by_cases hule : u ≤ 2
          · have heq : boss2DoubleUnit u = ((2 - u) * boss2LogG 0 + (u - 1) * boss2LogG2 0, 0) := by
              simp only [boss2DoubleUnit, not_le.2 (by linarith : (0 : ℝ) < u),
                not_le.2 hu_gt1, hule, ite_false, ite_true]
            have hval2' : ((2 - (2 : ℝ)) * boss2LogG 0 + (2 - 1) * boss2LogG2 0, (0 : ℝ)) = (boss2LogG2 0, 0) := by
              apply Prod.ext <;> dsimp only <;> ring
            rw [heq, hval2, ← hval2']
            exact h1p (lt_of_lt_of_le hu (le_trans (min_le_left _ _) (min_le_left _ _)))
          · have heq : boss2DoubleUnit u = boss2LogG2 ((3 - u)⁻¹ - 1) • e_r ((3 - u)⁻¹ - 1) := by
              simp only [boss2DoubleUnit, not_le.2 (by linarith : (0 : ℝ) < u),
                not_le.2 hu_gt1, hule, hu_lt3, ite_false, ite_true]
            have hval2' : boss2LogG2 ((3 - (2 : ℝ))⁻¹ - 1) • e_r ((3 - (2 : ℝ))⁻¹ - 1) = (boss2LogG2 0, 0) := by
              have h32 : (3 - (2 : ℝ))⁻¹ - 1 = 0 := by norm_num
              rw [h32]; apply Prod.ext <;> simp [e_r]
            rw [heq, hval2, ← hval2']
            exact h2p (lt_of_lt_of_le hu (le_trans (min_le_left _ _) (min_le_right _ _)))
        · have h2lt : 2 < u₀ := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h2e)
          have hca : ContinuousAt (fun u : ℝ => boss2LogG2 ((3 - u)⁻¹ - 1) • e_r ((3 - u)⁻¹ - 1)) u₀ :=
            (hc3 u₀ ⟨by linarith, hu0_lt3⟩).continuousAt (Ioo_mem_nhds (by linarith) hu0_lt3)
          refine hca.congr ?_
          filter_upwards [Ioo_mem_nhds h2lt hu0_lt3] with u hu
          simp only [boss2DoubleUnit, not_le.2 (by linarith [hu.1] : (0 : ℝ) < u),
            not_le.2 (by linarith [hu.1] : (1 : ℝ) < u), not_le.2 hu.1, hu.2, ite_false, ite_true]

private lemma boss2DoubleUnit_periodic_continuous :
    Continuous (fun t : ℝ => boss2DoubleUnit (t - 3 * (⌊t / 3⌋ : ℝ))) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set k : ℤ := ⌊t₀ / 3⌋
  have hk_le : 3 * (k : ℝ) ≤ t₀ := by
    have := Int.floor_le (t₀ / 3); linarith
  have hk_lt : t₀ < 3 * ((k : ℝ) + 1) := by
    have := Int.lt_floor_add_one (t₀ / 3); linarith
  by_cases hgt : 3 * (k : ℝ) < t₀
  · have hfl : ∀ t ∈ Set.Ioo (3 * (k : ℝ)) (3 * ((k : ℝ) + 1)), ⌊t / 3⌋ = k := by
      intro t ht
      rw [Int.floor_eq_iff]
      constructor <;> linarith [ht.1, ht.2]
    have hca : ContinuousAt (fun t : ℝ => boss2DoubleUnit (t - 3 * (k : ℝ))) t₀ := by
      have hu_mem : t₀ - 3 * (k : ℝ) ∈ Set.Ioo (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
      have h1 := (boss2DoubleUnit_continuousOn _ hu_mem).continuousAt (Ioo_mem_nhds hu_mem.1 hu_mem.2)
      have hsub : ContinuousAt (fun t : ℝ => t - 3 * (k : ℝ)) t₀ :=
        continuousAt_id.sub continuousAt_const
      exact ContinuousAt.comp (g := boss2DoubleUnit) h1 hsub
    refine hca.congr ?_
    filter_upwards [Ioo_mem_nhds hgt hk_lt] with t ht
    rw [hfl t ht]
  · have ht0_eq : t₀ = 3 * (k : ℝ) := le_antisymm (le_of_not_gt hgt) hk_le
    have hval0 : boss2DoubleUnit (t₀ - 3 * (⌊t₀ / 3⌋ : ℝ)) = 0 := by
      have h0 : t₀ - 3 * (k : ℝ) = 0 := by linarith
      change boss2DoubleUnit (t₀ - 3 * (k : ℝ)) = 0
      rw [h0]; simp [boss2DoubleUnit]
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.1 boss2LogG_tendsto) ε hε
    obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.1 boss2LogG2_tendsto) ε hε
    set M : ℝ := max (max M₁ M₂) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨min (1 / 2) (1 / (M + 2)), by positivity, fun t ht => ?_⟩
    rw [hval0, dist_zero_right]
    have htd : |t - 3 * (k : ℝ)| < min (1 / 2) (1 / (M + 2)) := by
      simpa [Real.dist_eq, ht0_eq] using ht
    have ht_half : |t - 3 * (k : ℝ)| < 1 / 2 := lt_of_lt_of_le htd (min_le_left _ _)
    have ht_M : |t - 3 * (k : ℝ)| < 1 / (M + 2) := lt_of_lt_of_le htd (min_le_right _ _)
    by_cases hge : 3 * (k : ℝ) ≤ t
    · have hfl : ⌊t / 3⌋ = k := by
        rw [Int.floor_eq_iff]
        constructor <;> linarith [(abs_lt.1 ht_half).2]
      rw [hfl]
      set u : ℝ := t - 3 * (k : ℝ)
      by_cases hu0 : u ≤ 0
      · simp [boss2DoubleUnit, hu0, hε]
      · have hu_pos : 0 < u := lt_of_not_ge hu0
        have hu_le1 : u ≤ 1 := by linarith [(abs_lt.1 ht_half).2]
        have hu_ltM : u < 1 / (M + 2) := by
          have := (abs_lt.1 ht_M).2; dsimp only [u]; linarith
        have hθ_ge : M ≤ u⁻¹ - 1 := by
          have h1 : (M + 2) < u⁻¹ := by
            rw [lt_inv_comm₀ (by positivity) hu_pos]
            simpa [one_div] using hu_ltM
          linarith
        have hg_lt : boss2LogG (u⁻¹ - 1) < ε := by
          have h := hM₁ (u⁻¹ - 1) (le_trans (le_trans (le_max_left M₁ M₂) (le_max_left _ _)) hθ_ge)
          rw [Real.dist_eq, sub_zero, abs_of_pos (boss2LogG_pos (by linarith))] at h
          exact h
        simp only [boss2DoubleUnit, hu0, hu_le1, ite_false, ite_true]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (boss2LogG_pos (by linarith))]
        calc boss2LogG (u⁻¹ - 1) * ‖e_r (u⁻¹ - 1)‖ ≤ boss2LogG (u⁻¹ - 1) * 1 :=
              mul_le_mul_of_nonneg_left (norm_e_r_le _) (le_of_lt (boss2LogG_pos (by linarith)))
          _ = boss2LogG (u⁻¹ - 1) := mul_one _
          _ < ε := hg_lt
    · have hlt : t < 3 * (k : ℝ) := lt_of_not_ge hge
      have hfl : ⌊t / 3⌋ = k - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith [(abs_lt.1 ht_half).1]
      rw [hfl]
      set u : ℝ := t - 3 * ((k - 1 : ℤ) : ℝ)
      have hu_eq : 3 - u = 3 * (k : ℝ) - t := by dsimp only [u]; push_cast; ring
      have h3u_pos : 0 < 3 - u := by linarith
      have hu_gt2 : 2 < u := by linarith [(abs_lt.1 ht_half).1]
      have hu_lt3 : u < 3 := by linarith
      have h3u_ltM : 3 - u < 1 / (M + 2) := by
        have := (abs_lt.1 ht_M).1; linarith
      have hθ_ge : M ≤ (3 - u)⁻¹ - 1 := by
        have h1 : (M + 2) < (3 - u)⁻¹ := by
          rw [lt_inv_comm₀ (by positivity) h3u_pos]
          simpa [one_div] using h3u_ltM
        linarith
      have hg_lt : boss2LogG2 ((3 - u)⁻¹ - 1) < ε := by
        have h := hM₂ ((3 - u)⁻¹ - 1) (le_trans (le_trans (le_max_right M₁ M₂) (le_max_left _ _)) hθ_ge)
        rw [Real.dist_eq, sub_zero, abs_of_pos (boss2LogG2_pos (by linarith))] at h
        exact h
      simp only [boss2DoubleUnit, not_le.2 (by linarith : (0 : ℝ) < u),
        not_le.2 (by linarith : (1 : ℝ) < u), not_le.2 hu_gt2, hu_lt3, ite_false, ite_true]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (boss2LogG2_pos (by linarith))]
      calc boss2LogG2 ((3 - u)⁻¹ - 1) * ‖e_r ((3 - u)⁻¹ - 1)‖ ≤ boss2LogG2 ((3 - u)⁻¹ - 1) * 1 :=
            mul_le_mul_of_nonneg_left (norm_e_r_le _) (le_of_lt (boss2LogG2_pos (by linarith)))
        _ = boss2LogG2 ((3 - u)⁻¹ - 1) := mul_one _
        _ < ε := hg_lt

/-- **Corollary 4.2 (explicit Jordan closure)**:
`boss2DoubleSpiral` is a continuous, `3`-periodic, simple closed Jordan curve (injective on `[0, 3)`)
that contains the entire warped logarithmic spiral arm `boss2Spiral '' [0, ∞)`. -/
theorem boss2DoubleSpiral_jordan :
    Continuous boss2DoubleSpiral ∧
    Function.Periodic boss2DoubleSpiral 3 ∧
    Set.InjOn boss2DoubleSpiral (Set.Ico (0 : ℝ) 3) ∧
    boss2Spiral '' Set.Ici (0 : ℝ) ⊆ Set.range boss2DoubleSpiral := by
  have hlog0_gt : boss2LogG2 0 < boss2LogG 0 := by
    unfold boss2LogG2 boss2LogG
    have h1 : 0 < Real.log (0 + 3) := lt_trans zero_lt_one (log_add_three_gt_one le_rfl)
    have hlt : Real.log (0 + 3) < Real.log (0 + 3 + Real.pi) :=
      Real.log_lt_log (by norm_num) (by linarith [Real.pi_pos])
    exact inv_strictAnti₀ h1 hlt
  have hlog2_pos0 : 0 < boss2LogG2 0 := boss2LogG2_pos le_rfl
  have hcont_phi : Continuous boss2Phi := by unfold boss2Phi; fun_prop
  have hcont : Continuous boss2DoubleSpiral := hcont_phi.comp boss2DoubleUnit_periodic_continuous
  -- `3`-periodicity.
  have hper : Function.Periodic boss2DoubleSpiral 3 := by
    intro t
    unfold boss2DoubleSpiral
    have hfl : ⌊(t + 3) / 3⌋ = ⌊t / 3⌋ + 1 := by
      have : (t + 3) / 3 = t / 3 + 1 := by ring
      rw [this, Int.floor_add_one]
    rw [hfl]
    push_cast
    ring_nf
  -- Injectivity on `[0, 3)`.
  have hinj_unit : Set.InjOn boss2DoubleUnit (Set.Ico (0 : ℝ) 3) := by
    -- Helper: two points of Arm 1 and Arm 2 never coincide.
    have hdisj_arms : ∀ θ₁ ≥ (0 : ℝ), ∀ θ₂ ≥ (0 : ℝ),
        boss2LogG θ₁ • e_r θ₁ ≠ boss2LogG2 θ₂ • e_r θ₂ := by
      intro θ₁ h₁ θ₂ h₂ heq
      have hg1 : 0 < boss2LogG θ₁ := boss2LogG_pos h₁
      have hg2 : 0 < boss2LogG2 θ₂ := boss2LogG2_pos h₂
      have hnorm : boss2LogG θ₁ = boss2LogG2 θ₂ := by
        have hn1 : euclNorm (boss2LogG θ₁ • e_r θ₁) = boss2LogG θ₁ := by
          rw [euclNorm_smul (le_of_lt hg1), euclNorm_e_r, mul_one]
        have hn2 : euclNorm (boss2LogG2 θ₂ • e_r θ₂) = boss2LogG2 θ₂ := by
          rw [euclNorm_smul (le_of_lt hg2), euclNorm_e_r, mul_one]
        rw [← hn1, ← hn2, heq]
      have hθ_eq : θ₁ = θ₂ + Real.pi := by
        have hlog_eq : Real.log (θ₁ + 3) = Real.log (θ₂ + 3 + Real.pi) :=
          inv_injective hnorm
        have hlin := Real.log_injOn_pos (Set.mem_Ioi.2 (by linarith))
          (Set.mem_Ioi.2 (by linarith [Real.pi_pos])) hlog_eq
        linarith
      have her_eq : e_r θ₁ = e_r θ₂ := by
        rw [hnorm] at heq
        exact smul_right_injective Pt (ne_of_gt hg2) heq
      rw [hθ_eq] at her_eq
      have hcos : Real.cos (θ₂ + Real.pi) = Real.cos θ₂ := congrArg Prod.fst her_eq
      have hsin : Real.sin (θ₂ + Real.pi) = Real.sin θ₂ := congrArg Prod.snd her_eq
      rw [Real.cos_add_pi] at hcos
      rw [Real.sin_add_pi] at hsin
      have hc0 : Real.cos θ₂ = 0 := by linarith
      have hs0 : Real.sin θ₂ = 0 := by linarith
      have h1 := Real.cos_sq_add_sin_sq θ₂
      rw [hc0, hs0] at h1; norm_num at h1
    -- Helper: Arm 1 never hits the open connecting segment `(boss2LogG2 0, boss2LogG 0) × {0}`.
    have hdisj_arm1_seg : ∀ θ ≥ (0 : ℝ), ∀ x : ℝ,
        boss2LogG2 0 < x → x < boss2LogG 0 → boss2LogG θ • e_r θ ≠ (x, 0) := by
      intro θ hθ x hx1 hx2 heq
      have hg : 0 < boss2LogG θ := boss2LogG_pos hθ
      have hx_pos : 0 < x := lt_trans hlog2_pos0 hx1
      have hfst : boss2LogG θ * Real.cos θ = x := congrArg Prod.fst heq
      have hsnd : boss2LogG θ * Real.sin θ = 0 := congrArg Prod.snd heq
      have hsin0 : Real.sin θ = 0 := (mul_eq_zero.1 hsnd).resolve_left (ne_of_gt hg)
      have hcos_sq : Real.cos θ ^ 2 = 1 := by
        have h := Real.cos_sq_add_sin_sq θ; rw [hsin0] at h; linarith
      have hcos_pos : 0 < Real.cos θ := by nlinarith
      have hcos1 : Real.cos θ = 1 := by
        rcases sq_eq_one_iff.1 hcos_sq with h | h
        · exact h
        · linarith
      have hgx : boss2LogG θ = x := by rw [hcos1, mul_one] at hfst; exact hfst
      have hθ_ne0 : θ ≠ 0 := by
        intro h0; subst h0; linarith
      have hθ_pos : 0 < θ := lt_of_le_of_ne hθ (Ne.symm hθ_ne0)
      have hθ_ge_pi : Real.pi ≤ θ := by
        by_contra hlt
        push Not at hlt
        have hsp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hlt
        linarith
      have hle : boss2LogG θ ≤ boss2LogG2 0 := by
        unfold boss2LogG boss2LogG2
        have h1 : 0 < Real.log (0 + 3 + Real.pi) := inv_pos.1 hlog2_pos0
        have hlog_le : Real.log (0 + 3 + Real.pi) ≤ Real.log (θ + 3) :=
          Real.log_le_log (by linarith [Real.pi_pos]) (by linarith)
        exact inv_anti₀ h1 hlog_le
      linarith
    -- Helper: nonzero norm on `(0, 3)`.
    have hnz_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 3, boss2DoubleUnit u ≠ 0 := by
      intro u hu h0
      by_cases h1 : u ≤ 1
      · simp only [boss2DoubleUnit, not_le.2 hu.1, h1, ite_false, ite_true] at h0
        have hθ : 0 ≤ u⁻¹ - 1 := by
          have : (1 : ℝ) ≤ u⁻¹ := one_le_inv₀ hu.1 |>.2 h1; linarith
        have hg : 0 < boss2LogG (u⁻¹ - 1) := boss2LogG_pos hθ
        have hn : euclNorm (boss2LogG (u⁻¹ - 1) • e_r (u⁻¹ - 1)) = boss2LogG (u⁻¹ - 1) := by
          rw [euclNorm_smul (le_of_lt hg), euclNorm_e_r, mul_one]
        rw [h0] at hn; unfold euclNorm at hn; norm_num at hn; linarith
      · by_cases h2 : u ≤ 2
        · simp only [boss2DoubleUnit, not_le.2 hu.1, h1, h2, ite_false, ite_true] at h0
          have hf := congrArg Prod.fst h0
          simp only [Prod.fst_zero] at hf
          have : 0 < (2 - u) * boss2LogG 0 + (u - 1) * boss2LogG2 0 := by
            have h1' : 0 ≤ (2 - u) * boss2LogG 0 := mul_nonneg (by linarith) (le_of_lt (boss2LogG_pos le_rfl))
            have h2' : 0 < (u - 1) * boss2LogG2 0 := mul_pos (by linarith) hlog2_pos0
            linarith
          linarith
        · simp only [boss2DoubleUnit, not_le.2 hu.1, h1, h2, hu.2, ite_false, ite_true] at h0
          have hθ : 0 ≤ (3 - u)⁻¹ - 1 := by
            have h3u : 0 < 3 - u := by linarith [hu.2]
            have : (1 : ℝ) ≤ (3 - u)⁻¹ := (one_le_inv₀ h3u).2 (by linarith)
            linarith
          have hg : 0 < boss2LogG2 ((3 - u)⁻¹ - 1) := boss2LogG2_pos hθ
          have hn : euclNorm (boss2LogG2 ((3 - u)⁻¹ - 1) • e_r ((3 - u)⁻¹ - 1)) = boss2LogG2 ((3 - u)⁻¹ - 1) := by
            rw [euclNorm_smul (le_of_lt hg), euclNorm_e_r, mul_one]
          rw [h0] at hn; unfold euclNorm at hn; norm_num at hn; linarith
    -- Helper: `boss2DoubleUnit u₁ = boss2DoubleUnit u₂` with `u₁ < u₂` in `[0, 3)` is impossible.
    have hlt_ne : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ < u₂ → u₂ < 3 → boss2DoubleUnit u₁ ≠ boss2DoubleUnit u₂ := by
      intro u₁ u₂ hu1 hlt hu2 heq
      by_cases h1z : u₁ = 0
      · subst h1z
        have h0 : boss2DoubleUnit 0 = 0 := by simp [boss2DoubleUnit]
        rw [h0] at heq
        exact hnz_pos u₂ ⟨hlt, hu2⟩ heq.symm
      · have hu1_pos : 0 < u₁ := lt_of_le_of_ne hu1 (Ne.symm h1z)
        have hu2_pos : 0 < u₂ := lt_trans hu1_pos hlt
        by_cases h1a : u₁ ≤ 1
        · have hθ1 : 0 ≤ u₁⁻¹ - 1 := by have := (one_le_inv₀ hu1_pos).2 h1a; linarith
          have hf1 : boss2DoubleUnit u₁ = boss2LogG (u₁⁻¹ - 1) • e_r (u₁⁻¹ - 1) := by
            simp only [boss2DoubleUnit, not_le.2 hu1_pos, h1a, ite_false, ite_true]
          by_cases h2a : u₂ ≤ 1
          · have hθ2 : 0 ≤ u₂⁻¹ - 1 := by have := (one_le_inv₀ hu2_pos).2 h2a; linarith
            have hf2 : boss2DoubleUnit u₂ = boss2LogG (u₂⁻¹ - 1) • e_r (u₂⁻¹ - 1) := by
              simp only [boss2DoubleUnit, not_le.2 hu2_pos, h2a, ite_false, ite_true]
            rw [hf1, hf2] at heq
            have hnorm : boss2LogG (u₁⁻¹ - 1) = boss2LogG (u₂⁻¹ - 1) := by
              have hn1 : euclNorm (boss2LogG (u₁⁻¹ - 1) • e_r (u₁⁻¹ - 1)) = boss2LogG (u₁⁻¹ - 1) := by
                rw [euclNorm_smul (le_of_lt (boss2LogG_pos hθ1)), euclNorm_e_r, mul_one]
              have hn2 : euclNorm (boss2LogG (u₂⁻¹ - 1) • e_r (u₂⁻¹ - 1)) = boss2LogG (u₂⁻¹ - 1) := by
                rw [euclNorm_smul (le_of_lt (boss2LogG_pos hθ2)), euclNorm_e_r, mul_one]
              rw [← hn1, ← hn2, heq]
            have hinv_lt : u₂⁻¹ - 1 < u₁⁻¹ - 1 := by
              have := inv_strictAnti₀ hu1_pos hlt; linarith
            exact ne_of_lt (boss2LogG_strictAnti hθ2 hθ1 hinv_lt) hnorm
          · by_cases h2b : u₂ < 2
            · have hf2 : boss2DoubleUnit u₂ = ((2 - u₂) * boss2LogG 0 + (u₂ - 1) * boss2LogG2 0, 0) := by
                simp only [boss2DoubleUnit, not_le.2 hu2_pos, h2a, le_of_lt h2b, ite_false, ite_true]
              rw [hf1, hf2] at heq
              have hx1 : boss2LogG2 0 < (2 - u₂) * boss2LogG 0 + (u₂ - 1) * boss2LogG2 0 := by nlinarith
              have hx2 : (2 - u₂) * boss2LogG 0 + (u₂ - 1) * boss2LogG2 0 < boss2LogG 0 := by nlinarith
              exact hdisj_arm1_seg (u₁⁻¹ - 1) hθ1 _ hx1 hx2 heq
            · have h2ge : 2 ≤ u₂ := le_of_not_gt h2b
              have hθ2 : 0 ≤ (3 - u₂)⁻¹ - 1 := by
                have := (one_le_inv₀ (by linarith : 0 < 3 - u₂)).2 (by linarith); linarith
              have hf2 : boss2DoubleUnit u₂ = boss2LogG2 ((3 - u₂)⁻¹ - 1) • e_r ((3 - u₂)⁻¹ - 1) := by
                rcases eq_or_lt_of_le h2ge with rfl | h2gt
                · simp only [boss2DoubleUnit, show ¬ ((2 : ℝ) ≤ 0) by norm_num,
                    show ¬ ((2 : ℝ) ≤ 1) by norm_num, ite_false, le_refl, ite_true]
                  have h32 : (3 - (2 : ℝ))⁻¹ - 1 = 0 := by norm_num
                  rw [h32]; apply Prod.ext <;> simp [e_r] <;> ring
                · simp only [boss2DoubleUnit, not_le.2 hu2_pos, h2a,
                    not_le.2 h2gt, hu2, ite_false, ite_true]
              rw [hf1, hf2] at heq
              exact hdisj_arms (u₁⁻¹ - 1) hθ1 ((3 - u₂)⁻¹ - 1) hθ2 heq
        · by_cases h1b : u₁ < 2
          · have hf1 : boss2DoubleUnit u₁ = ((2 - u₁) * boss2LogG 0 + (u₁ - 1) * boss2LogG2 0, 0) := by
              simp only [boss2DoubleUnit, not_le.2 hu1_pos, h1a, le_of_lt h1b, ite_false, ite_true]
            have hx1 : boss2LogG2 0 < (2 - u₁) * boss2LogG 0 + (u₁ - 1) * boss2LogG2 0 := by nlinarith
            have h2gt1 : ¬ u₂ ≤ 1 := not_le.2 (by linarith : (1 : ℝ) < u₂)
            by_cases h2b : u₂ ≤ 2
            · have hf2 : boss2DoubleUnit u₂ = ((2 - u₂) * boss2LogG 0 + (u₂ - 1) * boss2LogG2 0, 0) := by
                simp only [boss2DoubleUnit, not_le.2 hu2_pos, h2gt1, h2b, ite_false, ite_true]
              rw [hf1, hf2] at heq
              have hf := congrArg Prod.fst heq
              dsimp only at hf
              nlinarith
            · have h2gt : 2 < u₂ := lt_of_not_ge h2b
              have hθ2 : 0 ≤ (3 - u₂)⁻¹ - 1 := by
                have := (one_le_inv₀ (by linarith : 0 < 3 - u₂)).2 (by linarith); linarith
              have hf2 : boss2DoubleUnit u₂ = boss2LogG2 ((3 - u₂)⁻¹ - 1) • e_r ((3 - u₂)⁻¹ - 1) := by
                simp only [boss2DoubleUnit, not_le.2 hu2_pos, h2gt1, h2b, hu2, ite_false, ite_true]
              rw [hf1, hf2] at heq
              have hn1 : euclNorm ((2 - u₁) * boss2LogG 0 + (u₁ - 1) * boss2LogG2 0, (0 : ℝ)) =
                  (2 - u₁) * boss2LogG 0 + (u₁ - 1) * boss2LogG2 0 := by
                unfold euclNorm
                simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero]
                exact Real.sqrt_sq (by linarith)
              have hn2 : euclNorm (boss2LogG2 ((3 - u₂)⁻¹ - 1) • e_r ((3 - u₂)⁻¹ - 1)) =
                  boss2LogG2 ((3 - u₂)⁻¹ - 1) := by
                rw [euclNorm_smul (le_of_lt (boss2LogG2_pos hθ2)), euclNorm_e_r, mul_one]
              have hle2 : boss2LogG2 ((3 - u₂)⁻¹ - 1) ≤ boss2LogG2 0 :=
                boss2LogG2_strictAnti.antitoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hθ2) hθ2
              have hneq := congrArg euclNorm heq
              rw [hn1, hn2] at hneq
              linarith
          · have h1ge : 2 ≤ u₁ := le_of_not_gt h1b
            have h2gt : 2 < u₂ := lt_of_le_of_lt h1ge hlt
            have h2gt1 : ¬ u₂ ≤ 1 := not_le.2 (by linarith : (1 : ℝ) < u₂)
            have h1lt3 : u₁ < 3 := lt_trans hlt hu2
            have hθ1 : 0 ≤ (3 - u₁)⁻¹ - 1 := by
              have := (one_le_inv₀ (by linarith : 0 < 3 - u₁)).2 (by linarith); linarith
            have hθ2 : 0 ≤ (3 - u₂)⁻¹ - 1 := by
              have := (one_le_inv₀ (by linarith : 0 < 3 - u₂)).2 (by linarith); linarith
            have hf1 : boss2DoubleUnit u₁ = boss2LogG2 ((3 - u₁)⁻¹ - 1) • e_r ((3 - u₁)⁻¹ - 1) := by
              rcases eq_or_lt_of_le h1ge with rfl | h1gt
              · simp only [boss2DoubleUnit, show ¬ ((2 : ℝ) ≤ 0) by norm_num,
                  show ¬ ((2 : ℝ) ≤ 1) by norm_num, ite_false, le_refl, ite_true]
                have h32 : (3 - (2 : ℝ))⁻¹ - 1 = 0 := by norm_num
                rw [h32]; apply Prod.ext <;> simp [e_r] <;> ring
              · simp only [boss2DoubleUnit, not_le.2 hu1_pos, h1a,
                  not_le.2 h1gt, h1lt3, ite_false, ite_true]
            have hf2 : boss2DoubleUnit u₂ = boss2LogG2 ((3 - u₂)⁻¹ - 1) • e_r ((3 - u₂)⁻¹ - 1) := by
              simp only [boss2DoubleUnit, not_le.2 hu2_pos, h2gt1,
                not_le.2 h2gt, hu2, ite_false, ite_true]
            rw [hf1, hf2] at heq
            have hnorm : boss2LogG2 ((3 - u₁)⁻¹ - 1) = boss2LogG2 ((3 - u₂)⁻¹ - 1) := by
              have hn1 : euclNorm (boss2LogG2 ((3 - u₁)⁻¹ - 1) • e_r ((3 - u₁)⁻¹ - 1)) =
                  boss2LogG2 ((3 - u₁)⁻¹ - 1) := by
                rw [euclNorm_smul (le_of_lt (boss2LogG2_pos hθ1)), euclNorm_e_r, mul_one]
              have hn2 : euclNorm (boss2LogG2 ((3 - u₂)⁻¹ - 1) • e_r ((3 - u₂)⁻¹ - 1)) =
                  boss2LogG2 ((3 - u₂)⁻¹ - 1) := by
                rw [euclNorm_smul (le_of_lt (boss2LogG2_pos hθ2)), euclNorm_e_r, mul_one]
              rw [← hn1, ← hn2, heq]
            have hinv_lt : (3 - u₁)⁻¹ - 1 < (3 - u₂)⁻¹ - 1 := by
              have := inv_strictAnti₀ (by linarith : 0 < 3 - u₂) (by linarith : 3 - u₂ < 3 - u₁)
              linarith
            exact ne_of_lt (boss2LogG2_strictAnti hθ1 hθ2 hinv_lt) hnorm.symm
    intro u₁ hu₁ u₂ hu₂ heq
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · exact (hlt_ne u₁ u₂ hu₁.1 hlt hu₂.2 heq).elim
    · rfl
    · exact (hlt_ne u₂ u₁ hu₂.1 hgt hu₁.2 heq.symm).elim
  have hinj : Set.InjOn boss2DoubleSpiral (Set.Ico (0 : ℝ) 3) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hfl1 : ⌊t₁ / 3⌋ = 0 := Int.floor_eq_iff.2 ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
    have hfl2 : ⌊t₂ / 3⌋ = 0 := Int.floor_eq_iff.2 ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    have hunit_eq : boss2DoubleUnit t₁ = boss2DoubleUnit t₂ := by
      have h := congrArg boss2PhiInv heq
      simpa only [boss2DoubleSpiral, boss2Phi_leftInv, hfl1, hfl2, Int.cast_zero, mul_zero, sub_zero] using h
    exact hinj_unit ht₁ ht₂ hunit_eq
  -- Contains the primary spiral arm `boss2Spiral '' [0, ∞)`.
  have hsub : boss2Spiral '' Set.Ici (0 : ℝ) ⊆ Set.range boss2DoubleSpiral := by
    rintro q ⟨θ, hθ, rfl⟩
    set u : ℝ := (θ + 1)⁻¹
    have hu_pos : 0 < u := inv_pos.2 (by linarith [Set.mem_Ici.1 hθ])
    have hu_le1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Set.mem_Ici.1 hθ])
    have hfl : ⌊u / 3⌋ = 0 := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    refine ⟨u, ?_⟩
    simp only [boss2DoubleSpiral, hfl, Int.cast_zero, mul_zero, sub_zero, boss2DoubleUnit,
      not_le.2 hu_pos, hu_le1, ite_false, ite_true]
    have hinv : u⁻¹ - 1 = θ := by dsimp only [u]; rw [inv_inv]; ring
    rw [hinv]; rfl
  exact ⟨hcont, hper, hinj, hsub⟩

/-- **Corollary 4.2 (zero area of the explicit double spiral Jordan curve)**:
The full image of the closed double logarithmic spiral `boss2DoubleSpiral` has planar Lebesgue measure `0`. -/
theorem boss2DoubleSpiral_measure_zero :
    volume (Set.range boss2DoubleSpiral) = 0 := by
  let arm2 : ℝ → Pt := fun θ => boss2Phi (boss2LogG2 θ • e_r θ)
  have harm2_zero : volume (arm2 '' Set.Ici (0 : ℝ)) = 0 := by
    let L : Set Pt := Set.Ici (0 : ℝ) ×ˢ {(0 : ℝ)}
    have hL_zero : volume L = 0 := by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, mul_zero]
    let Ψ : Pt → Pt := fun p => arm2 p.1
    have hΨ_diff : DifferentiableOn ℝ Ψ L := by
      intro p hp
      have hp1 : 0 ≤ p.1 := hp.1
      have hpos : 0 < p.1 + 3 + Real.pi := by linarith [Real.pi_pos]
      have hlog_pos : 0 < Real.log (p.1 + 3 + Real.pi) := inv_pos.1 (boss2LogG2_pos hp1)
      have hg : DifferentiableAt ℝ boss2LogG2 p.1 := by
        have hlin : DifferentiableAt ℝ (fun t : ℝ => t + 3 + Real.pi) p.1 := by fun_prop
        have hlog : DifferentiableAt ℝ (fun t : ℝ => Real.log (t + 3 + Real.pi)) p.1 :=
          hlin.log (ne_of_gt hpos)
        exact hlog.inv (ne_of_gt hlog_pos)
      have hpol : DifferentiableAt ℝ (fun θ => boss2LogG2 θ • e_r θ) p.1 := by
        have hcos : DifferentiableAt ℝ Real.cos p.1 := Real.differentiableAt_cos
        have hsin : DifferentiableAt ℝ Real.sin p.1 := Real.differentiableAt_sin
        exact (hg.mul hcos).prodMk (hg.mul hsin)
      have harm_d : DifferentiableAt ℝ arm2 p.1 :=
        (hasFDerivAt_boss2Phi _).differentiableAt.comp p.1 hpol
      exact (harm_d.comp p differentiableAt_fst).differentiableWithinAt
    have heq : arm2 '' Set.Ici (0 : ℝ) = Ψ '' L := by
      ext q; constructor
      · rintro ⟨θ, hθ, rfl⟩; exact ⟨(θ, 0), ⟨hθ, rfl⟩, rfl⟩
      · rintro ⟨⟨θ, _⟩, ⟨hθ, _⟩, rfl⟩; exact ⟨θ, hθ, rfl⟩
    rw [heq]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hΨ_diff hL_zero
  have hseg_zero : volume (boss2Phi '' (Set.univ ×ˢ {(0 : ℝ)})) = 0 := by
    have haxis : volume ((Set.univ : Set ℝ) ×ˢ {(0 : ℝ)}) = 0 := by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hdiff : Differentiable ℝ boss2Phi := fun p => (hasFDerivAt_boss2Phi p).differentiableAt
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff.differentiableOn haxis
  have hsub : Set.range boss2DoubleSpiral ⊆
      (boss2Spiral '' Set.Ici (0 : ℝ) ∪ {(0 : Pt)}) ∪
      (arm2 '' Set.Ici (0 : ℝ) ∪ boss2Phi '' (Set.univ ×ˢ {(0 : ℝ)})) := by
    rintro q ⟨t, rfl⟩
    set u : ℝ := t - 3 * (⌊t / 3⌋ : ℝ)
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith [Int.floor_le (t / 3)]
    have hu3 : u < 3 := by dsimp only [u]; linarith [Int.lt_floor_add_one (t / 3)]
    change boss2Phi (boss2DoubleUnit u) ∈ _
    by_cases h0 : u ≤ 0
    · left; right
      simp only [boss2DoubleUnit, h0, ite_true, Set.mem_singleton_iff]
      apply Prod.ext <;> simp [boss2Phi]
    · by_cases h1 : u ≤ 1
      · left; left
        have hu_pos : 0 < u := lt_of_not_ge h0
        have hθ : 0 ≤ u⁻¹ - 1 := by have := (one_le_inv₀ hu_pos).2 h1; linarith
        refine ⟨u⁻¹ - 1, hθ, ?_⟩
        simp only [boss2DoubleUnit, h0, h1, ite_false, ite_true]; rfl
      · by_cases h2 : u ≤ 2
        · right; right
          simp only [boss2DoubleUnit, h0, h1, h2, ite_false, ite_true]
          exact ⟨((2 - u) * boss2LogG 0 + (u - 1) * boss2LogG2 0, 0), ⟨trivial, rfl⟩, rfl⟩
        · right; left
          have h3u : 0 < 3 - u := by linarith
          have hθ : 0 ≤ (3 - u)⁻¹ - 1 := by have := (one_le_inv₀ h3u).2 (by linarith); linarith
          refine ⟨(3 - u)⁻¹ - 1, hθ, ?_⟩
          simp only [boss2DoubleUnit, h0, h1, h2, hu3, ite_false, ite_true]; rfl
  exact measure_mono_null hsub (measure_union_null boss2Spiral_measure_zero (measure_union_null harm2_zero hseg_zero))

/-- **Corollary 4.2 (outside Stromquist 1989 — failure of local monotonicity at `0`)**:
For every nonzero direction `w ∈ ℝ²` and every radius `δ > 0`, `boss2Spiral` enters the open
disk `‖p‖₂ < δ` permanently while its projection `θ ↦ ⟨boss2Spiral θ, w⟩` strictly increases
and then strictly decreases (in fact changes sign across `0`), so no neighborhood of `0` on any
curve containing `boss2Spiral` is monotone in any direction. -/
theorem boss2Spiral_not_locally_monotone_at_zero (w : Pt) (hw : w ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₁ θ₂ θ₃ : ℝ, 0 ≤ θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < θ₃ ∧
      (∀ θ ≥ θ₁, euclNorm (boss2Spiral θ) < δ) ∧
      (boss2Spiral θ₁).1 * w.1 + (boss2Spiral θ₁).2 * w.2 <
        (boss2Spiral θ₂).1 * w.1 + (boss2Spiral θ₂).2 * w.2 ∧
      (boss2Spiral θ₃).1 * w.1 + (boss2Spiral θ₃).2 * w.2 <
        (boss2Spiral θ₂).1 * w.1 + (boss2Spiral θ₂).2 * w.2 := by
  have hw_pos : 0 < euclNorm w := euclNorm_pos_of_ne_zero hw
  set α : ℝ := argPt w
  have hw_pol : euclNorm w • e_r α = w := polar_repr hw
  have hw1 : w.1 = euclNorm w * Real.cos α := by simpa [e_r] using (congrArg Prod.fst hw_pol).symm
  have hw2 : w.2 = euclNorm w * Real.sin α := by simpa [e_r] using (congrArg Prod.snd hw_pol).symm
  -- Quadratic perturbation bound for `boss2Phi p - p` on `disk 1`.
  have hphi_err : ∀ p : Pt, euclNorm p ≤ 1 → euclNorm (boss2Phi p - p) ≤ (euclNorm p) ^ 2 := by
    intro p hp
    have hp1 : |p.1| ≤ euclNorm p := (abs_fst_le_norm p).trans (norm_le_euclNorm p)
    have hp2 : |p.2| ≤ euclNorm p := (abs_snd_le_norm p).trans (norm_le_euclNorm p)
    have hp_nn : 0 ≤ euclNorm p := euclNorm_nonneg p
    have hp2_sq : p.2 ^ 2 ≤ (euclNorm p) ^ 2 := by rw [← sq_abs p.2]; nlinarith [abs_nonneg p.2]
    set u : ℝ := p.1 + (1 / 5 : ℝ) * p.2 ^ 2
    have hu : |u| ≤ (6 / 5 : ℝ) * euclNorm p := by
      have h1 : |(1 / 5 : ℝ) * p.2 ^ 2| = (1 / 5 : ℝ) * p.2 ^ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), abs_of_nonneg (sq_nonneg p.2)]
      calc |u| ≤ |p.1| + |(1 / 5 : ℝ) * p.2 ^ 2| := abs_add_le _ _
        _ = |p.1| + (1 / 5 : ℝ) * p.2 ^ 2 := by rw [h1]
        _ ≤ euclNorm p + (1 / 5 : ℝ) * (euclNorm p) ^ 2 := by linarith
        _ ≤ (6 / 5 : ℝ) * euclNorm p := by nlinarith
    have hu_sq : u ^ 2 ≤ (36 / 25 : ℝ) * (euclNorm p) ^ 2 := by
      rw [← sq_abs u]
      have := pow_le_pow_left₀ (abs_nonneg u) hu 2
      nlinarith
    have he1 : |(boss2Phi p - p).1| ≤ (1 / 2 : ℝ) * (euclNorm p) ^ 2 := by
      have h : (boss2Phi p - p).1 = (1 / 5 : ℝ) * p.2 ^ 2 := by dsimp [boss2Phi]; ring
      rw [h, abs_of_nonneg (by positivity)]
      linarith [sq_nonneg (euclNorm p)]
    have he2 : |(boss2Phi p - p).2| ≤ (1 / 2 : ℝ) * (euclNorm p) ^ 2 := by
      have h : (boss2Phi p - p).2 = (3 / 20 : ℝ) * u ^ 2 := by dsimp [boss2Phi, u]; ring
      rw [h, abs_of_nonneg (by positivity)]
      linarith [sq_nonneg (euclNorm p)]
    have hnorm_le : ‖boss2Phi p - p‖ ≤ (1 / 2 : ℝ) * (euclNorm p) ^ 2 := by
      rw [norm_pt_eq]; exact max_le he1 he2
    calc euclNorm (boss2Phi p - p) ≤ 2 * ‖boss2Phi p - p‖ := euclNorm_le_two_mul_norm _
      _ ≤ (euclNorm p) ^ 2 := by linarith
  -- Choose threshold `η := min (δ / 3) (1 / 2)` and large `T ≥ 0` with `g θ < η` for `θ ≥ T`.
  set η : ℝ := min (δ / 3) (1 / 2)
  have hη_pos : 0 < η := by positivity
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 boss2LogG_tendsto) η hη_pos
  obtain ⟨m, hm⟩ := exists_nat_ge (max T 0 - α + 2 * Real.pi)
  set θ₁ : ℝ := α + ((m : ℝ) * (2 * Real.pi)) + Real.pi
  set θ₂ : ℝ := α + (((m : ℝ) + 1) * (2 * Real.pi))
  set θ₃ : ℝ := α + (((m : ℝ) + 1) * (2 * Real.pi)) + Real.pi
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hθ1_ge_T : T ≤ θ₁ := by
    have h1 : max T 0 ≤ α + (m : ℝ) + 2 * Real.pi := by linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmax := le_max_left T 0
    nlinarith
  have hθ1_nn : 0 ≤ θ₁ := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmax := le_max_right T 0
    nlinarith
  have h12 : θ₁ < θ₂ := by dsimp only [θ₁, θ₂]; linarith [Real.pi_pos]
  have h23 : θ₂ < θ₃ := by dsimp only [θ₂, θ₃]; linarith [Real.pi_pos]
  have hg_lt_η : ∀ θ ≥ θ₁, boss2LogG θ < η := by
    intro θ hθ
    have h := hT θ (le_trans hθ1_ge_T hθ)
    rw [Real.dist_eq, sub_zero, abs_of_pos (boss2LogG_pos (le_trans hθ1_nn hθ))] at h
    exact h
  have htail_ball : ∀ θ ≥ θ₁, euclNorm (boss2Spiral θ) < δ := by
    intro θ hθ
    have hθ0 : 0 ≤ θ := le_trans hθ1_nn hθ
    have hg_pos : 0 < boss2LogG θ := boss2LogG_pos hθ0
    have hg_lt : boss2LogG θ < η := hg_lt_η θ hθ
    have hg_le1 : boss2LogG θ ≤ 1 := by linarith [min_le_right (δ / 3) (1 / 2)]
    set p : Pt := boss2LogG θ • e_r θ
    have hp_norm : euclNorm p = boss2LogG θ := by
      dsimp only [p]; rw [euclNorm_smul (le_of_lt hg_pos), euclNorm_e_r, mul_one]
    have herr := hphi_err p (by rw [hp_norm]; exact hg_le1)
    have htri : euclNorm (boss2Phi p) ≤ euclNorm (boss2Phi p - p) + euclNorm p := by
      simpa [sub_add_cancel] using euclNorm_add_le (boss2Phi p - p) p
    have hη_δ : η ≤ δ / 3 := min_le_left _ _
    have hp_sq : (boss2LogG θ) ^ 2 ≤ boss2LogG θ := by nlinarith
    change euclNorm (boss2Phi p) < δ
    rw [hp_norm] at herr htri
    linarith
  -- Cauchy-Schwarz for the error term `|⟨boss2Phi p - p, w⟩| ≤ euclNorm (boss2Phi p - p) * euclNorm w`.
  have hdot_err : ∀ θ ≥ θ₁,
      |((boss2Spiral θ).1 - (boss2LogG θ • e_r θ).1) * w.1 +
       ((boss2Spiral θ).2 - (boss2LogG θ • e_r θ).2) * w.2| ≤
      (boss2LogG θ) ^ 2 * euclNorm w := by
    intro θ hθ
    have hθ0 : 0 ≤ θ := le_trans hθ1_nn hθ
    have hg_pos : 0 < boss2LogG θ := boss2LogG_pos hθ0
    have hg_le1 : boss2LogG θ ≤ 1 := by linarith [hg_lt_η θ hθ, min_le_right (δ / 3) (1 / 2)]
    set p : Pt := boss2LogG θ • e_r θ
    have hp_norm : euclNorm p = boss2LogG θ := by
      dsimp only [p]; rw [euclNorm_smul (le_of_lt hg_pos), euclNorm_e_r, mul_one]
    set e : Pt := boss2Phi p - p
    have hcs : |e.1 * w.1 + e.2 * w.2| ≤ euclNorm e * euclNorm w := by
      have hsq : (e.1 * w.1 + e.2 * w.2) ^ 2 ≤ (euclNorm e * euclNorm w) ^ 2 := by
        rw [mul_pow, euclNorm_sq, euclNorm_sq]
        nlinarith [sq_nonneg (e.1 * w.2 - e.2 * w.1)]
      have hnn : 0 ≤ euclNorm e * euclNorm w := mul_nonneg (euclNorm_nonneg e) (euclNorm_nonneg w)
      have habs : |e.1 * w.1 + e.2 * w.2| ^ 2 ≤ (euclNorm e * euclNorm w) ^ 2 := by
        rwa [sq_abs]
      nlinarith [abs_nonneg (e.1 * w.1 + e.2 * w.2)]
    have herr := hphi_err p (by rw [hp_norm]; exact hg_le1)
    rw [hp_norm] at herr
    have hrew : ((boss2Spiral θ).1 - p.1) * w.1 + ((boss2Spiral θ).2 - p.2) * w.2 = e.1 * w.1 + e.2 * w.2 := rfl
    rw [hrew]
    exact hcs.trans (mul_le_mul_of_nonneg_right herr (le_of_lt hw_pos))
  -- Evaluate the linear part at `θ₁, θ₂, θ₃`: strictly `< 0`, `> 0`, `< 0`.
  have hproj1 : (boss2Spiral θ₁).1 * w.1 + (boss2Spiral θ₁).2 * w.2 < 0 := by
    have hg_pos : 0 < boss2LogG θ₁ := boss2LogG_pos hθ1_nn
    have hg_lt : boss2LogG θ₁ < 1 / 2 := lt_of_lt_of_le (hg_lt_η θ₁ le_rfl) (min_le_right _ _)
    have hcos : Real.cos θ₁ = -Real.cos α := by
      have h : θ₁ = (α + Real.pi) + (m : ℕ) * (2 * Real.pi) := by dsimp only [θ₁]; ring
      rw [h, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
    have hsin : Real.sin θ₁ = -Real.sin α := by
      have h : θ₁ = (α + Real.pi) + (m : ℕ) * (2 * Real.pi) := by dsimp only [θ₁]; ring
      rw [h, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
    have hmain : (boss2LogG θ₁ • e_r θ₁).1 * w.1 + (boss2LogG θ₁ • e_r θ₁).2 * w.2 =
        -(boss2LogG θ₁ * euclNorm w) := by
      simp only [e_r, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hcos, hsin, hw1, hw2]
      calc boss2LogG θ₁ * -Real.cos α * (euclNorm w * Real.cos α) +
           boss2LogG θ₁ * -Real.sin α * (euclNorm w * Real.sin α)
          = -(boss2LogG θ₁ * euclNorm w) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        _ = -(boss2LogG θ₁ * euclNorm w) := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have herr := (abs_le.1 (hdot_err θ₁ le_rfl)).2
    have hsq : boss2LogG θ₁ ^ 2 * euclNorm w < boss2LogG θ₁ * euclNorm w := by
      have h1 : boss2LogG θ₁ ^ 2 < boss2LogG θ₁ := by nlinarith
      exact mul_lt_mul_of_pos_right h1 hw_pos
    linarith
  have hproj2 : 0 < (boss2Spiral θ₂).1 * w.1 + (boss2Spiral θ₂).2 * w.2 := by
    have hg_pos : 0 < boss2LogG θ₂ := boss2LogG_pos (by linarith)
    have hg_lt : boss2LogG θ₂ < 1 / 2 := lt_of_lt_of_le (hg_lt_η θ₂ (le_of_lt h12)) (min_le_right _ _)
    have hcos : Real.cos θ₂ = Real.cos α := by
      have h : θ₂ = α + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by dsimp only [θ₂]; push_cast; ring
      rw [h, Real.cos_add_nat_mul_two_pi]
    have hsin : Real.sin θ₂ = Real.sin α := by
      have h : θ₂ = α + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by dsimp only [θ₂]; push_cast; ring
      rw [h, Real.sin_add_nat_mul_two_pi]
    have hmain : (boss2LogG θ₂ • e_r θ₂).1 * w.1 + (boss2LogG θ₂ • e_r θ₂).2 * w.2 =
        boss2LogG θ₂ * euclNorm w := by
      simp only [e_r, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hcos, hsin, hw1, hw2]
      calc boss2LogG θ₂ * Real.cos α * (euclNorm w * Real.cos α) +
           boss2LogG θ₂ * Real.sin α * (euclNorm w * Real.sin α)
          = (boss2LogG θ₂ * euclNorm w) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        _ = boss2LogG θ₂ * euclNorm w := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have herr := (abs_le.1 (hdot_err θ₂ (le_of_lt h12))).1
    have hsq : boss2LogG θ₂ ^ 2 * euclNorm w < boss2LogG θ₂ * euclNorm w := by
      have h1 : boss2LogG θ₂ ^ 2 < boss2LogG θ₂ := by nlinarith
      exact mul_lt_mul_of_pos_right h1 hw_pos
    linarith
  have hproj3 : (boss2Spiral θ₃).1 * w.1 + (boss2Spiral θ₃).2 * w.2 < 0 := by
    have hg_pos : 0 < boss2LogG θ₃ := boss2LogG_pos (by linarith)
    have hg_lt : boss2LogG θ₃ < 1 / 2 := lt_of_lt_of_le (hg_lt_η θ₃ (le_of_lt (lt_trans h12 h23))) (min_le_right _ _)
    have hcos : Real.cos θ₃ = -Real.cos α := by
      have h : θ₃ = (α + Real.pi) + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by dsimp only [θ₃]; push_cast; ring
      rw [h, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
    have hsin : Real.sin θ₃ = -Real.sin α := by
      have h : θ₃ = (α + Real.pi) + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by dsimp only [θ₃]; push_cast; ring
      rw [h, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
    have hmain : (boss2LogG θ₃ • e_r θ₃).1 * w.1 + (boss2LogG θ₃ • e_r θ₃).2 * w.2 =
        -(boss2LogG θ₃ * euclNorm w) := by
      simp only [e_r, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hcos, hsin, hw1, hw2]
      calc boss2LogG θ₃ * -Real.cos α * (euclNorm w * Real.cos α) +
           boss2LogG θ₃ * -Real.sin α * (euclNorm w * Real.sin α)
          = -(boss2LogG θ₃ * euclNorm w) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        _ = -(boss2LogG θ₃ * euclNorm w) := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have herr := (abs_le.1 (hdot_err θ₃ (le_of_lt (lt_trans h12 h23)))).2
    have hsq : boss2LogG θ₃ ^ 2 * euclNorm w < boss2LogG θ₃ * euclNorm w := by
      have h1 : boss2LogG θ₃ ^ 2 < boss2LogG θ₃ := by nlinarith
      exact mul_lt_mul_of_pos_right h1 hw_pos
    linarith
  exact ⟨θ₁, θ₂, θ₃, hθ1_nn, h12, h23, htail_ball, lt_trans hproj1 hproj2, lt_trans hproj3 hproj2⟩

end ToeplitzPicket
