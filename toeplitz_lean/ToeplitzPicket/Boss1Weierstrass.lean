import ToeplitzPicket.ContractionLemma
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace ToeplitzPicket

/-! ## Euclidean Disk & Polar Partial Sums -/

/-- Closed Euclidean disk of radius `R` in `ℝ²`. -/
def disk (R : ℝ) : Set Pt := {p : Pt | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2}

lemma convex_disk (R : ℝ) : Convex ℝ (disk R) := by
  intro p hp q hq a b ha hb hab
  change (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 ≤ R ^ 2
  have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 := hp
  have hq' : q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 := hq
  have hid : (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 =
      a * (p.1 ^ 2 + p.2 ^ 2) + b * (q.1 ^ 2 + q.2 ^ 2) -
      a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
    have h1 : a ^ 2 = a - a * b := by nlinarith
    have h2 : b ^ 2 = b - a * b := by nlinarith
    nlinarith
  have hnonneg : 0 ≤ a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by positivity
  nlinarith

lemma mem_disk_polar {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (θ : ℝ) :
    r • e_r θ ∈ disk R := by
  change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ≤ R ^ 2
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have heq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [hcs, mul_one]
  rw [heq]
  nlinarith

/-- Mean value inequality for `Φ` on the closed Euclidean disk `disk R`. -/
lemma norm_Phi_sub_le_on_disk {Φ : Pt → Pt} {dΦ : Pt → (Pt →L[ℝ] Pt)} {R K₁ : ℝ}
    (hΦ : ∀ p, HasFDerivAt Φ (dΦ p) p)
    (hK₁ : ∀ p ∈ disk R, ‖dΦ p‖ ≤ K₁)
    {p q : Pt} (hp : p ∈ disk R) (hq : q ∈ disk R) :
    ‖Φ p - Φ q‖ ≤ K₁ * ‖p - q‖ := by
  exact (convex_disk R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hΦ x).hasFDerivWithinAt) hK₁ hq hp

/-- `N`-th partial sum `r_N(θ) = R₀ + ∑_{n=1}^N a_n cos(ω_n θ + φ_n)`. -/
noncomputable def rPart (R₀ : ℝ) (a : ℕ → ℝ) (ω : ℕ → ℕ) (φ : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  R₀ + ∑ n ∈ Finset.Icc 1 N, a n * Real.cos ((ω n : ℝ) * θ + φ n)

/-- Derivative `r_N'(θ) = ∑_{n=1}^N -a_n ω_n sin(ω_n θ + φ_n)`. -/
noncomputable def rPartDeriv (a : ℕ → ℝ) (ω : ℕ → ℕ) (φ : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, -(a n * (ω n : ℝ) * Real.sin ((ω n : ℝ) * θ + φ n))

/-- Derivative norm upper bound `M_N = ∑_{n=1}^N a_n ω_n`. -/
noncomputable def MBound (a : ℕ → ℝ) (ω : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, a n * (ω n : ℝ)

/-- Limit radial profile `r(θ) = R₀ + ∑_{n=1}^∞ a_n cos(ω_n θ + φ_n)`. -/
noncomputable def rLim (R₀ : ℝ) (a : ℕ → ℝ) (ω : ℕ → ℕ) (φ : ℕ → ℝ) (θ : ℝ) : ℝ :=
  R₀ + ∑' n : ℕ, a (n + 1) * Real.cos ((ω (n + 1) : ℝ) * θ + φ (n + 1))

lemma rPart_succ (R₀ : ℝ) (a : ℕ → ℝ) (ω : ℕ → ℕ) (φ : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
    rPart R₀ a ω φ (N + 1) θ =
      rPart R₀ a ω φ N θ + a (N + 1) * Real.cos ((ω (N + 1) : ℝ) * θ + φ (N + 1)) := by
  simp only [rPart]
  rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N))]
  ring

lemma rPartDeriv_succ (a : ℕ → ℝ) (ω : ℕ → ℕ) (φ : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
    rPartDeriv a ω φ (N + 1) θ =
      rPartDeriv a ω φ N θ - a (N + 1) * (ω (N + 1) : ℝ) * Real.sin ((ω (N + 1) : ℝ) * θ + φ (N + 1)) := by
  simp only [rPartDeriv]
  rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N))]
  ring

lemma hasDerivAt_rPart (R₀ : ℝ) (a : ℕ → ℝ) (ω : ℕ → ℕ) (φ : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
    HasDerivAt (rPart R₀ a ω φ N) (rPartDeriv a ω φ N θ) θ := by
  have hsum : HasDerivAt
      (fun t => ∑ n ∈ Finset.Icc 1 N, a n * Real.cos ((ω n : ℝ) * t + φ n))
      (∑ n ∈ Finset.Icc 1 N, -(a n * (ω n : ℝ) * Real.sin ((ω n : ℝ) * θ + φ n))) θ := by
    apply HasDerivAt.fun_sum
    intro n _
    have hlin : HasDerivAt (fun t : ℝ => (ω n : ℝ) * t + φ n) (ω n : ℝ) θ := by
      simpa using ((hasDerivAt_id θ).const_mul (ω n : ℝ)).add_const (φ n)
    have hcos : HasDerivAt (fun t : ℝ => Real.cos ((ω n : ℝ) * t + φ n))
        (-Real.sin ((ω n : ℝ) * θ + φ n) * (ω n : ℝ)) θ :=
      hlin.cos
    have hmul := hcos.const_mul (a n)
    convert hmul using 1
    ring
  exact hsum.const_add R₀

lemma abs_rPartDeriv_le {a : ℕ → ℝ} {ω : ℕ → ℕ} {φ : ℕ → ℝ}
    (ha : ∀ n ≥ 1, 0 ≤ a n) (N : ℕ) (θ : ℝ) :
    |rPartDeriv a ω φ N θ| ≤ MBound a ω N := by
  unfold rPartDeriv MBound
  calc |∑ n ∈ Finset.Icc 1 N, -(a n * (ω n : ℝ) * Real.sin ((ω n : ℝ) * θ + φ n))|
      ≤ ∑ n ∈ Finset.Icc 1 N, |-(a n * (ω n : ℝ) * Real.sin ((ω n : ℝ) * θ + φ n))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, a n * (ω n : ℝ) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        have han : 0 ≤ a n := ha n hn1
        have hωn : (0 : ℝ) ≤ (ω n : ℝ) := Nat.cast_nonneg _
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg han, abs_of_nonneg hωn]
        calc a n * (ω n : ℝ) * |Real.sin ((ω n : ℝ) * θ + φ n)|
            ≤ a n * (ω n : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg han hωn)
          _ = a n * (ω n : ℝ) := mul_one _

lemma abs_rPart_sub_le {R₀ : ℝ} {a : ℕ → ℝ} {ω : ℕ → ℕ} {φ : ℕ → ℝ}
    (ha : ∀ n ≥ 1, 0 ≤ a n) (N : ℕ) (θ₁ θ₂ : ℝ) :
    |rPart R₀ a ω φ N θ₁ - rPart R₀ a ω φ N θ₂| ≤ MBound a ω N * |θ₁ - θ₂| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := rPart R₀ a ω φ N) (f' := rPartDeriv a ω φ N)
    (fun x _ => (hasDerivAt_rPart R₀ a ω φ N x).hasDerivWithinAt)
    (fun x _ => by simpa [Real.norm_eq_abs] using abs_rPartDeriv_le ha N x)
    (Set.mem_univ θ₂) (Set.mem_univ θ₁)
  simpa [Real.norm_eq_abs] using h

lemma sum_Icc_eq_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), Finset.sum_range_succ, ih]

lemma rPart_bounds {R₀ : ℝ} {a : ℕ → ℝ} {ω : ℕ → ℕ} {φ : ℕ → ℝ}
    (ha : ∀ n ≥ 1, 0 ≤ a n) (hsum : Summable (fun n : ℕ => a (n + 1))) (N : ℕ) (θ : ℝ) :
    R₀ - (∑' n : ℕ, a (n + 1)) ≤ rPart R₀ a ω φ N θ ∧
    rPart R₀ a ω φ N θ ≤ R₀ + (∑' n : ℕ, a (n + 1)) := by
  have habs : |∑ n ∈ Finset.Icc 1 N, a n * Real.cos ((ω n : ℝ) * θ + φ n)| ≤
      ∑' n : ℕ, a (n + 1) := by
    calc |∑ n ∈ Finset.Icc 1 N, a n * Real.cos ((ω n : ℝ) * θ + φ n)|
        ≤ ∑ n ∈ Finset.Icc 1 N, |a n * Real.cos ((ω n : ℝ) * θ + φ n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, a n := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have han : 0 ≤ a n := ha n (Finset.mem_Icc.1 hn).1
          rw [abs_mul, abs_of_nonneg han]
          calc a n * |Real.cos ((ω n : ℝ) * θ + φ n)| ≤ a n * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) han
            _ = a n := mul_one _
      _ = ∑ n ∈ Finset.range N, a (n + 1) := sum_Icc_eq_range a N
      _ ≤ ∑' n : ℕ, a (n + 1) :=
          hsum.sum_le_tsum (Finset.range N) (fun n _ => ha (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
  have h1 := abs_le.1 habs
  unfold rPart
  constructor <;> linarith

lemma continuous_rLim {R₀ : ℝ} {a : ℕ → ℝ} {ω : ℕ → ℕ} {φ : ℕ → ℝ}
    (ha : ∀ n ≥ 1, 0 ≤ a n) (hsum : Summable (fun n : ℕ => a (n + 1))) :
    Continuous (rLim R₀ a ω φ) := by
  unfold rLim
  refine continuous_const.add ?_
  refine continuous_tsum (u := fun n => a (n + 1)) ?_ hsum ?_
  · intro n
    exact continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))
  · intro n θ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))]
    calc a (n + 1) * |Real.cos ((ω (n + 1) : ℝ) * θ + φ (n + 1))|
        ≤ a (n + 1) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
          (ha (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
      _ = a (n + 1) := mul_one _

lemma tendsto_rPart_of_tendsto {R₀ : ℝ} {a : ℕ → ℝ} {ω : ℕ → ℕ} {φ : ℕ → ℝ}
    (ha : ∀ n ≥ 1, 0 ≤ a n) (hsum : Summable (fun n : ℕ => a (n + 1)))
    {θseq : ℕ → ℝ} {θ_lim : ℝ} (hθ : Filter.Tendsto θseq Filter.atTop (nhds θ_lim)) :
    Filter.Tendsto (fun N => rPart R₀ a ω φ N (θseq N)) Filter.atTop
      (nhds (rLim R₀ a ω φ θ_lim)) := by
  have hcont : Filter.Tendsto (fun N => rLim R₀ a ω φ (θseq N)) Filter.atTop
      (nhds (rLim R₀ a ω φ θ_lim)) :=
    ((continuous_rLim ha hsum).tendsto θ_lim).comp hθ
  have htail : Filter.Tendsto (fun N => ∑' n : ℕ, a (N + n + 1)) Filter.atTop (nhds 0) := by
    have h1 := hsum.tendsto_sum_tsum_nat
    -- `∑' n, a (N + n + 1) = (∑' n, a (n + 1)) - ∑ n ∈ range N, a (n + 1) → 0`.
    have heq : (fun N => ∑' n : ℕ, a (N + n + 1)) =
        (fun N => (∑' n : ℕ, a (n + 1)) - ∑ n ∈ Finset.range N, a (n + 1)) := by
      ext N
      have hsplit := hsum.sum_add_tsum_nat_add N
      have hshift : (fun n : ℕ => a (n + N + 1)) = (fun n : ℕ => a (N + n + 1)) := by
        ext n; ring_nf
      rw [hshift] at hsplit
      linarith
    rw [heq]
    have h0 := (tendsto_const_nhds (x := ∑' n : ℕ, a (n + 1))).sub hsum.hasSum.tendsto_sum_nat
    simpa using h0
  have hdiff_zero : Filter.Tendsto (fun N => rPart R₀ a ω φ N (θseq N) - rLim R₀ a ω φ (θseq N))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N => ?_) htail
    rw [Real.norm_eq_abs]
    have hsumm : Summable (fun n : ℕ => a (n + 1) * Real.cos ((ω (n + 1) : ℝ) * θseq N + φ (n + 1))) := by
      refine Summable.of_norm_bounded hsum (fun n => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))]
      calc a (n + 1) * |Real.cos ((ω (n + 1) : ℝ) * θseq N + φ (n + 1))|
          ≤ a (n + 1) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (ha (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
        _ = a (n + 1) := mul_one _
    have hsplit := hsumm.sum_add_tsum_nat_add N
    have hsub : rPart R₀ a ω φ N (θseq N) - rLim R₀ a ω φ (θseq N) =
        -(∑' n : ℕ, a (n + N + 1) * Real.cos ((ω (n + N + 1) : ℝ) * θseq N + φ (n + N + 1))) := by
      unfold rPart rLim
      rw [sum_Icc_eq_range]
      linarith
    rw [hsub, abs_neg]
    have hsumm_tail : Summable (fun n : ℕ => a (N + n + 1)) := by
      simpa [add_comm] using (summable_nat_add_iff N).2 hsum
    have hsumm_term_norm : Summable (fun n : ℕ => ‖a (n + N + 1) *
        Real.cos ((ω (n + N + 1) : ℝ) * θseq N + φ (n + N + 1))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsumm_tail
      rw [Real.norm_eq_abs, abs_mul]
      have heqn : n + N + 1 = N + n + 1 := by omega
      rw [heqn, abs_of_nonneg (ha (N + n + 1) (Nat.succ_le_succ (Nat.zero_le _)))]
      calc a (N + n + 1) * |Real.cos ((ω (N + n + 1) : ℝ) * θseq N + φ (N + n + 1))|
          ≤ a (N + n + 1) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (ha (N + n + 1) (Nat.succ_le_succ (Nat.zero_le _)))
        _ = a (N + n + 1) := mul_one _
    calc |∑' n : ℕ, a (n + N + 1) * Real.cos ((ω (n + N + 1) : ℝ) * θseq N + φ (n + N + 1))|
        = ‖∑' n : ℕ, a (n + N + 1) * Real.cos ((ω (n + N + 1) : ℝ) * θseq N + φ (n + N + 1))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖a (n + N + 1) * Real.cos ((ω (n + N + 1) : ℝ) * θseq N + φ (n + N + 1))‖ :=
          norm_tsum_le_tsum_norm hsumm_term_norm
      _ ≤ ∑' n : ℕ, a (N + n + 1) := by
          refine Summable.tsum_le_tsum (fun n => ?_) hsumm_term_norm hsumm_tail
          rw [Real.norm_eq_abs, abs_mul]
          have heqn : n + N + 1 = N + n + 1 := by omega
          rw [heqn, abs_of_nonneg (ha (N + n + 1) (Nat.succ_le_succ (Nat.zero_le _)))]
          calc a (N + n + 1) * |Real.cos ((ω (N + n + 1) : ℝ) * θseq N + φ (N + n + 1))|
              ≤ a (N + n + 1) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                (ha (N + n + 1) (Nat.succ_le_succ (Nat.zero_le _)))
            _ = a (N + n + 1) := mul_one _
  have hcomb := hdiff_zero.add hcont
  simpa using hcomb

/-! ## Step 1 & Step 2: Monotone Radial Needle and `M_{N-1}`-Free Error Bound -/

private lemma neg_sin_ge_half {t : ℝ} (htL : 7 * Real.pi / 6 ≤ t) (htR : t ≤ 11 * Real.pi / 6) :
    1 / 2 ≤ -Real.sin t := by
  set u := t - Real.pi
  have ht : t = u + Real.pi := by ring
  rw [ht, Real.sin_add_pi, neg_neg]
  have huL : Real.pi / 6 ≤ u := by linarith
  have huR : u ≤ 5 * Real.pi / 6 := by linarith
  by_cases hmid : u ≤ Real.pi / 2
  · have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid huL
    simpa [Real.sin_pi_div_six] using hsin
  · push_neg at hmid
    have hvL : Real.pi / 6 ≤ Real.pi - u := by linarith
    have hvR : Real.pi - u ≤ Real.pi / 2 := by linarith
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hvR hvL
    rw [Real.sin_pi_sub] at hsin
    simpa [Real.sin_pi_div_six] using hsin

private lemma sqrt_three_div_two_ge : (3 : ℝ) / 4 ≤ Real.sqrt 3 / 2 := by
  have h : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- **Step 1 (Monotone Radial Needle Lemma)**:
Inside `[θ₀ - 2π/ω_{N+1}, θ₀ + 2π/ω_{N+1}]`, there is a monotone radial needle on which
`s ↦ r_{N+1}(θ) - r_N(θ₀)` bijectively covers `[-a_{N+1}/2, a_{N+1}/2]` with inverse `θ_inv`,
satisfying `|θ_inv s - θ₀| ≤ 2π/ω_{N+1}` and `r_{N+1}'(θ) > (1/4) a_{N+1} ω_{N+1}` throughout. -/
theorem exists_monotone_radial_needle
    {R₀ : ℝ} {a : ℕ → ℝ} {ω : ℕ → ℕ} {φ : ℕ → ℝ}
    (ha_pos : ∀ n ≥ 1, 0 < a n) (hω_pos : ∀ n ≥ 1, 0 < ω n)
    (N : ℕ) (θ₀ : ℝ)
    (h_lac : 2 * Real.pi * MBound a ω N / (a (N + 1) * (ω (N + 1) : ℝ)) ≤ 1 / 4) :
    ∃ (θ_L θ_R : ℝ) (θ_inv : ℝ → ℝ),
      θ_L < θ_R ∧
      (∀ θ ∈ Set.Icc θ_L θ_R, |θ - θ₀| ≤ 2 * Real.pi / (ω (N + 1) : ℝ)) ∧
      (∀ θ ∈ Set.Icc θ_L θ_R, (1 / 4 : ℝ) * a (N + 1) * (ω (N + 1) : ℝ) < rPartDeriv a ω φ (N + 1) θ) ∧
      StrictMonoOn (rPart R₀ a ω φ (N + 1)) (Set.Icc θ_L θ_R) ∧
      (∀ s ∈ Set.Icc (-(a (N + 1) / 2)) (a (N + 1) / 2),
        θ_inv s ∈ Set.Icc θ_L θ_R ∧
        rPart R₀ a ω φ (N + 1) (θ_inv s) = rPart R₀ a ω φ N θ₀ + s) ∧
      StrictMonoOn θ_inv (Set.Icc (-(a (N + 1) / 2)) (a (N + 1) / 2)) := by
  set an : ℝ := a (N + 1)
  set ωn : ℝ := (ω (N + 1) : ℝ)
  set φn : ℝ := φ (N + 1)
  have han : 0 < an := ha_pos (N + 1) (Nat.succ_le_succ (Nat.zero_le N))
  have hωn : 0 < ωn := Nat.cast_pos.2 (hω_pos (N + 1) (Nat.succ_le_succ (Nat.zero_le N)))
  have ha_nonneg : ∀ n ≥ 1, 0 ≤ a n := fun n hn => le_of_lt (ha_pos n hn)
  have hM_nonneg : 0 ≤ MBound a ω N :=
    Finset.sum_nonneg (fun n hn => mul_nonneg (ha_nonneg n (Finset.mem_Icc.1 hn).1) (Nat.cast_nonneg _))
  have h_lac_mul : 2 * Real.pi * MBound a ω N ≤ (1 / 4 : ℝ) * (an * ωn) := by
    rwa [div_le_iff₀ (mul_pos han hωn)] at h_lac
  have hM_lt : MBound a ω N < (1 / 4 : ℝ) * an * ωn := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  set x0 : ℝ := ωn * θ₀ + φn
  set m : ℤ := ⌊x0 / (2 * Real.pi)⌋
  set θ_L : ℝ := (2 * Real.pi * (m : ℝ) + 7 * Real.pi / 6 - φn) / ωn
  set θ_R : ℝ := (2 * Real.pi * (m : ℝ) + 11 * Real.pi / 6 - φn) / ωn
  have hm_le : (m : ℝ) ≤ x0 / (2 * Real.pi) := Int.floor_le _
  have hm_gt : x0 / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hx0_lo : 2 * Real.pi * (m : ℝ) ≤ x0 := by
    have := (le_div_iff₀ h2pi).1 hm_le
    linarith
  have hx0_hi : x0 < 2 * Real.pi * (m : ℝ) + 2 * Real.pi := by
    have := (div_lt_iff₀ h2pi).1 hm_gt
    linarith
  have hθ_lt : θ_L < θ_R := by
    apply div_lt_div_of_pos_right _ hωn
    linarith [Real.pi_pos]
  have hθ_dist : ∀ θ ∈ Set.Icc θ_L θ_R, |θ - θ₀| ≤ 2 * Real.pi / ωn := by
    intro θ hθ
    have hL : 2 * Real.pi * (m : ℝ) + 7 * Real.pi / 6 ≤ ωn * θ + φn := by
      have h1 : θ_L * ωn ≤ θ * ωn := mul_le_mul_of_nonneg_right hθ.1 (le_of_lt hωn)
      have h2 : θ_L * ωn = 2 * Real.pi * (m : ℝ) + 7 * Real.pi / 6 - φn :=
        div_mul_cancel₀ _ (ne_of_gt hωn)
      linarith
    have hR : ωn * θ + φn ≤ 2 * Real.pi * (m : ℝ) + 11 * Real.pi / 6 := by
      have h1 : θ * ωn ≤ θ_R * ωn := mul_le_mul_of_nonneg_right hθ.2 (le_of_lt hωn)
      have h2 : θ_R * ωn = 2 * Real.pi * (m : ℝ) + 11 * Real.pi / 6 - φn :=
        div_mul_cancel₀ _ (ne_of_gt hωn)
      linarith
    have hdiff : |ωn * (θ - θ₀)| ≤ 2 * Real.pi := by
      rw [abs_le]
      have hlin : ωn * (θ - θ₀) = (ωn * θ + φn) - x0 := by simp [x0]; ring
      rw [hlin]
      constructor <;> linarith [Real.pi_pos]
    rw [abs_mul, abs_of_pos hωn] at hdiff
    exact (le_div_iff₀ hωn).2 (by linarith)
  have hderiv : ∀ θ ∈ Set.Icc θ_L θ_R, (1 / 4 : ℝ) * an * ωn < rPartDeriv a ω φ (N + 1) θ := by
    intro θ hθ
    have hL : 2 * Real.pi * (m : ℝ) + 7 * Real.pi / 6 ≤ ωn * θ + φn := by
      have h1 : θ_L * ωn ≤ θ * ωn := mul_le_mul_of_nonneg_right hθ.1 (le_of_lt hωn)
      have h2 : θ_L * ωn = 2 * Real.pi * (m : ℝ) + 7 * Real.pi / 6 - φn :=
        div_mul_cancel₀ _ (ne_of_gt hωn)
      linarith
    have hR : ωn * θ + φn ≤ 2 * Real.pi * (m : ℝ) + 11 * Real.pi / 6 := by
      have h1 : θ * ωn ≤ θ_R * ωn := mul_le_mul_of_nonneg_right hθ.2 (le_of_lt hωn)
      have h2 : θ_R * ωn = 2 * Real.pi * (m : ℝ) + 11 * Real.pi / 6 - φn :=
        div_mul_cancel₀ _ (ne_of_gt hωn)
      linarith
    set t := ωn * θ + φn - (m : ℝ) * (2 * Real.pi)
    have ht_eq : ωn * θ + φn = t + (m : ℝ) * (2 * Real.pi) := by ring
    have hsin_eq : Real.sin (ωn * θ + φn) = Real.sin t := by
      rw [ht_eq, Real.sin_add_int_mul_two_pi]
    have hneg_sin : 1 / 2 ≤ -Real.sin (ωn * θ + φn) := by
      rw [hsin_eq]
      exact neg_sin_ge_half (by linarith) (by linarith)
    have hprev : -MBound a ω N ≤ rPartDeriv a ω φ N θ :=
      (abs_le.1 (abs_rPartDeriv_le ha_nonneg N θ)).1
    rw [rPartDeriv_succ]
    have hterm : (1 / 2 : ℝ) * an * ωn ≤ -(an * ωn * Real.sin (ωn * θ + φn)) := by
      have : an * ωn * (1 / 2) ≤ an * ωn * (-Real.sin (ωn * θ + φn)) :=
        mul_le_mul_of_nonneg_left hneg_sin (mul_nonneg (le_of_lt han) (le_of_lt hωn))
      linarith
    linarith
  have hmono : StrictMonoOn (rPart R₀ a ω φ (N + 1)) (Set.Icc θ_L θ_R) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc θ_L θ_R) ?_ ?_
    · exact (fun x _ => (hasDerivAt_rPart R₀ a ω φ (N + 1) x).continuousAt.continuousWithinAt)
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_rPart R₀ a ω φ (N + 1) x).deriv]
      exact lt_trans (by positivity) (hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  -- Endpoint bounds: `r_{N+1}(θ_L) - r_N(θ₀) ≤ -an/2` and `r_{N+1}(θ_R) - r_N(θ₀) ≥ an/2`.
  have hprev_diff : ∀ θ ∈ Set.Icc θ_L θ_R, |rPart R₀ a ω φ N θ - rPart R₀ a ω φ N θ₀| ≤ an / 4 := by
    intro θ hθ
    calc |rPart R₀ a ω φ N θ - rPart R₀ a ω φ N θ₀|
        ≤ MBound a ω N * |θ - θ₀| := abs_rPart_sub_le ha_nonneg N θ θ₀
      _ ≤ MBound a ω N * (2 * Real.pi / ωn) :=
          mul_le_mul_of_nonneg_left (hθ_dist θ hθ) hM_nonneg
      _ = (2 * Real.pi * MBound a ω N) / ωn := by ring
      _ ≤ ((1 / 4 : ℝ) * (an * ωn)) / ωn :=
          div_le_div_of_nonneg_right h_lac_mul (le_of_lt hωn)
      _ = an / 4 := by field_simp [ne_of_gt hωn]
  have hfL : rPart R₀ a ω φ (N + 1) θ_L ≤ rPart R₀ a ω φ N θ₀ - an / 2 := by
    rw [rPart_succ]
    have harg : ωn * θ_L + φn = 7 * Real.pi / 6 + (m : ℝ) * (2 * Real.pi) := by
      simp only [θ_L]
      field_simp [ne_of_gt hωn]
      ring
    have hcos : Real.cos (ωn * θ_L + φn) = -(Real.sqrt 3 / 2) := by
      rw [harg, Real.cos_add_int_mul_two_pi]
      have h7 : 7 * Real.pi / 6 = Real.pi / 6 + Real.pi := by ring
      rw [h7, Real.cos_add_pi, Real.cos_pi_div_six]
    have hdiffL := (abs_le.1 (hprev_diff θ_L ⟨le_refl _, le_of_lt hθ_lt⟩)).2
    have hsqrt := sqrt_three_div_two_ge
    rw [hcos]
    nlinarith
  have hfR : rPart R₀ a ω φ N θ₀ + an / 2 ≤ rPart R₀ a ω φ (N + 1) θ_R := by
    rw [rPart_succ]
    have harg : ωn * θ_R + φn = 11 * Real.pi / 6 + (m : ℝ) * (2 * Real.pi) := by
      simp only [θ_R]
      field_simp [ne_of_gt hωn]
      ring
    have hcos : Real.cos (ωn * θ_R + φn) = Real.sqrt 3 / 2 := by
      rw [harg, Real.cos_add_int_mul_two_pi]
      have h11 : 11 * Real.pi / 6 = 2 * Real.pi - Real.pi / 6 := by ring
      rw [h11, Real.cos_two_pi_sub, Real.cos_pi_div_six]
    have hdiffR := (abs_le.1 (hprev_diff θ_R ⟨le_of_lt hθ_lt, le_refl _⟩)).1
    have hsqrt := sqrt_three_div_two_ge
    rw [hcos]
    nlinarith
  -- Use IVT on `[θ_L, θ_R]` to construct `θ_inv`.
  have hcont : ContinuousOn (rPart R₀ a ω φ (N + 1)) (Set.Icc θ_L θ_R) :=
    fun x _ => (hasDerivAt_rPart R₀ a ω φ (N + 1) x).continuousAt.continuousWithinAt
  have hex : ∀ s : ℝ, s ∈ Set.Icc (-(an / 2)) (an / 2) →
      ∃ θ ∈ Set.Icc θ_L θ_R, rPart R₀ a ω φ (N + 1) θ = rPart R₀ a ω φ N θ₀ + s := by
    intro s hs
    have hmem : rPart R₀ a ω φ N θ₀ + s ∈
        Set.Icc (rPart R₀ a ω φ (N + 1) θ_L) (rPart R₀ a ω φ (N + 1) θ_R) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact intermediate_value_Icc (le_of_lt hθ_lt) hcont hmem
  let θ_inv : ℝ → ℝ := fun s =>
    if hs : s ∈ Set.Icc (-(an / 2)) (an / 2) then Classical.choose (hex s hs) else θ_L
  have hθ_inv_prop : ∀ s ∈ Set.Icc (-(an / 2)) (an / 2),
      θ_inv s ∈ Set.Icc θ_L θ_R ∧
      rPart R₀ a ω φ (N + 1) (θ_inv s) = rPart R₀ a ω φ N θ₀ + s := by
    intro s hs
    simp only [θ_inv, dif_pos hs]
    exact Classical.choose_spec (hex s hs)
  have hθ_inv_mono : StrictMonoOn θ_inv (Set.Icc (-(an / 2)) (an / 2)) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have hp1 := hθ_inv_prop s₁ hs₁
    have hp2 := hθ_inv_prop s₂ hs₂
    by_contra hge
    push_neg at hge
    rcases lt_or_eq_of_le hge with hgt | heq
    · have := hmono hp2.1 hp1.1 hgt
      linarith [hp1.2, hp2.2]
    · have : rPart R₀ a ω φ (N + 1) (θ_inv s₁) = rPart R₀ a ω φ (N + 1) (θ_inv s₂) :=
        congrArg _ heq.symm
      linarith [hp1.2, hp2.2]
  exact ⟨θ_L, θ_R, θ_inv, hθ_lt, hθ_dist, hderiv, hmono, hθ_inv_prop, hθ_inv_mono⟩

/-- **Step 2 (`M_{N-1}`-Free Error & Lipschitz Bounds)**:
Along a monotone radial needle `θ_inv`, the warped curve `C(s) = Φ((r₀ + s) e_r(θ_inv s))`
has remainder `E(s) = C(s) - Φ(r₀ e_r(θ₀)) - s u₀` satisfying `‖E(0)‖ ≤ η_N` and
`‖E(s₁) - E(s₂)‖ ≤ λ_N |s₁ - s₂|` on `[-a_{N+1}/2, a_{N+1}/2]`. -/
theorem radial_needle_error_and_lipschitz
    {R₀ : ℝ} {a : ℕ → ℝ} {ω : ℕ → ℕ} {φ : ℕ → ℝ}
    (ha_pos : ∀ n ≥ 1, 0 < a n) (hω_pos : ∀ n ≥ 1, 0 < ω n)
    (ha_sum : Summable (fun n : ℕ => a (n + 1)))
    {r_min r_max : ℝ} (hr_min_def : r_min = R₀ - ∑' n : ℕ, a (n + 1))
    (hr_max_def : r_max = R₀ + ∑' n : ℕ, a (n + 1))
    (hr_min_pos : 0 < r_min)
    {Φ : Pt → Pt} {dΦ : Pt → (Pt →L[ℝ] Pt)} {K₁ K₂ : ℝ}
    (hK₁_nonneg : 0 ≤ K₁) (hK₂_nonneg : 0 ≤ K₂)
    (hΦ : ∀ p, HasFDerivAt Φ (dΦ p) p)
    (hK₁ : ∀ p ∈ disk r_max, ‖dΦ p‖ ≤ K₁)
    (hK₂ : ∀ p ∈ disk r_max, ∀ q ∈ disk r_max, ‖dΦ p - dΦ q‖ ≤ K₂ * ‖p - q‖)
    {N : ℕ} {θ₀ θ_L θ_R : ℝ} {θ_inv : ℝ → ℝ}
    (hθ_dist : ∀ θ ∈ Set.Icc θ_L θ_R, |θ - θ₀| ≤ 2 * Real.pi / (ω (N + 1) : ℝ))
    (hderiv : ∀ θ ∈ Set.Icc θ_L θ_R, (1 / 4 : ℝ) * a (N + 1) * (ω (N + 1) : ℝ) < rPartDeriv a ω φ (N + 1) θ)
    (hmono : StrictMonoOn (rPart R₀ a ω φ (N + 1)) (Set.Icc θ_L θ_R))
    (hθ_inv : ∀ s ∈ Set.Icc (-(a (N + 1) / 2)) (a (N + 1) / 2),
      θ_inv s ∈ Set.Icc θ_L θ_R ∧
      rPart R₀ a ω φ (N + 1) (θ_inv s) = rPart R₀ a ω φ N θ₀ + s)
    (hθ_inv_mono : StrictMonoOn θ_inv (Set.Icc (-(a (N + 1) / 2)) (a (N + 1) / 2))) :
    let r₀ := rPart R₀ a ω φ N θ₀
    let p₀ := r₀ • e_r θ₀
    let u₀ := dΦ p₀ (e_r θ₀)
    let C : ℝ → Pt := fun s => Φ ((r₀ + s) • e_r (θ_inv s))
    let an := a (N + 1)
    let ωn := (ω (N + 1) : ℝ)
    let η := 2 * Real.pi * K₁ * r_max / ωn
    let lam := K₂ * (an / 2 + 2 * Real.pi * r_max / ωn) + K₁ * (2 * Real.pi / ωn + 4 * r_max / (an * ωn))
    ‖C 0 - Φ p₀‖ ≤ η ∧
    ∀ s₁ ∈ Set.Icc (-(an / 2)) (an / 2), ∀ s₂ ∈ Set.Icc (-(an / 2)) (an / 2),
      ‖(C s₁ - Φ p₀ - s₁ • u₀) - (C s₂ - Φ p₀ - s₂ • u₀)‖ ≤ lam * |s₁ - s₂| := by
  intro r₀ p₀ u₀ C an ωn η lam
  have han : 0 < an := ha_pos (N + 1) (Nat.succ_le_succ (Nat.zero_le N))
  have hωn : 0 < ωn := Nat.cast_pos.2 (hω_pos (N + 1) (Nat.succ_le_succ (Nat.zero_le N)))
  have ha_nonneg : ∀ n ≥ 1, 0 ≤ a n := fun n hn => le_of_lt (ha_pos n hn)
  have hsum_nonneg : 0 ≤ ∑' n : ℕ, a (n + 1) :=
    tsum_nonneg (fun n => ha_nonneg (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
  have hr_max_pos : 0 < r_max := by linarith
  have hr_bounds : ∀ M θ, r_min ≤ rPart R₀ a ω φ M θ ∧ rPart R₀ a ω φ M θ ≤ r_max := by
    intro M θ
    rw [hr_min_def, hr_max_def]
    exact rPart_bounds ha_nonneg ha_sum M θ
  have hp₀_disk : p₀ ∈ disk r_max :=
    mem_disk_polar (le_of_lt (lt_of_lt_of_le hr_min_pos (hr_bounds N θ₀).1)) (hr_bounds N θ₀).2 θ₀
  -- Part 1: Estimate at `s = 0` (independent of `M_N`!).
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(an / 2)) (an / 2) := ⟨by linarith, by linarith⟩
  have hC0 : ‖C 0 - Φ p₀‖ ≤ η := by
    have hq0_disk : (r₀ + 0) • e_r (θ_inv 0) ∈ disk r_max := by
      simpa using mem_disk_polar (le_of_lt (lt_of_lt_of_le hr_min_pos (hr_bounds N θ₀).1))
        (hr_bounds N θ₀).2 (θ_inv 0)
    have hq0_diff : ‖(r₀ + 0) • e_r (θ_inv 0) - p₀‖ ≤ r_max * (2 * Real.pi / ωn) := by
      have heq : (r₀ + 0) • e_r (θ_inv 0) - p₀ = r₀ • (e_r (θ_inv 0) - e_r θ₀) := by
        simp [p₀, smul_sub]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hr_min_pos (hr_bounds N θ₀).1)]
      calc r₀ * ‖e_r (θ_inv 0) - e_r θ₀‖
          ≤ r₀ * |θ_inv 0 - θ₀| :=
            mul_le_mul_of_nonneg_left (norm_e_r_sub_le _ _) (le_of_lt (lt_of_lt_of_le hr_min_pos (hr_bounds N θ₀).1))
        _ ≤ r_max * (2 * Real.pi / ωn) :=
            mul_le_mul (hr_bounds N θ₀).2 (hθ_dist (θ_inv 0) (hθ_inv 0 h0_mem).1) (abs_nonneg _) (le_of_lt hr_max_pos)
    calc ‖C 0 - Φ p₀‖ ≤ K₁ * ‖(r₀ + 0) • e_r (θ_inv 0) - p₀‖ :=
          norm_Phi_sub_le_on_disk hΦ hK₁ hq0_disk hp₀_disk
      _ ≤ K₁ * (r_max * (2 * Real.pi / ωn)) := mul_le_mul_of_nonneg_left hq0_diff hK₁_nonneg
      _ = η := by ring
  -- Part 2: Lipschitz bound via monotonicity of `θ ↦ lam * r_{N+1}(θ) ± ψ_i(θ)`.
  refine ⟨hC0, ?_⟩
  set ψ : ℝ → Pt := fun θ =>
    Φ (rPart R₀ a ω φ (N + 1) θ • e_r θ) - Φ p₀ - (rPart R₀ a ω φ (N + 1) θ - r₀) • u₀
  set θ_a := θ_inv (-(an / 2))
  set θ_b := θ_inv (an / 2)
  have hθa_mem : -(an / 2) ∈ Set.Icc (-(an / 2)) (an / 2) := ⟨le_refl _, by linarith⟩
  have hθb_mem : an / 2 ∈ Set.Icc (-(an / 2)) (an / 2) := ⟨by linarith, le_refl _⟩
  have hθab_le : θ_a ≤ θ_b := le_of_lt (hθ_inv_mono hθa_mem hθb_mem (by linarith))
  have hsub_Icc : Set.Icc θ_a θ_b ⊆ Set.Icc θ_L θ_R := fun θ hθ =>
    ⟨le_trans (hθ_inv _ hθa_mem).1.1 hθ.1, le_trans hθ.2 (hθ_inv _ hθb_mem).1.2⟩
  -- Derivative of `ψ` at any `θ`.
  have hψ_deriv : ∀ θ : ℝ, HasDerivAt ψ
      (dΦ (rPart R₀ a ω φ (N + 1) θ • e_r θ)
          (rPartDeriv a ω φ (N + 1) θ • e_r θ + rPart R₀ a ω φ (N + 1) θ • e_θ θ) -
        rPartDeriv a ω φ (N + 1) θ • u₀) θ := by
    intro θ
    have hr' := hasDerivAt_rPart R₀ a ω φ (N + 1) θ
    have her' : HasDerivAt e_r (e_θ θ) θ := by
      exact (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)
    have hq' : HasDerivAt (fun t => rPart R₀ a ω φ (N + 1) t • e_r t)
        (rPartDeriv a ω φ (N + 1) θ • e_r θ + rPart R₀ a ω φ (N + 1) θ • e_θ θ) θ := by
      have h := hr'.smul her'
      rw [add_comm (rPart R₀ a ω φ (N + 1) θ • e_θ θ)] at h
      exact h
    have hcomp : HasDerivAt (fun t => Φ (rPart R₀ a ω φ (N + 1) t • e_r t))
        (dΦ (rPart R₀ a ω φ (N + 1) θ • e_r θ)
          (rPartDeriv a ω φ (N + 1) θ • e_r θ + rPart R₀ a ω φ (N + 1) θ • e_θ θ)) θ :=
      (hΦ (rPart R₀ a ω φ (N + 1) θ • e_r θ)).comp_hasDerivAt θ hq'
    have hlin : HasDerivAt (fun t => (rPart R₀ a ω φ (N + 1) t - r₀) • u₀)
        (rPartDeriv a ω φ (N + 1) θ • u₀) θ :=
      (hr'.sub_const r₀).smul_const u₀
    exact (hcomp.sub_const (Φ p₀)).sub hlin
  -- Norm bound `‖ψ'(θ)‖ ≤ lam * r_{N+1}'(θ)` for all `θ ∈ [θ_a, θ_b]`.
  have hψ'_bound : ∀ θ ∈ Set.Icc θ_a θ_b,
      ‖dΦ (rPart R₀ a ω φ (N + 1) θ • e_r θ)
          (rPartDeriv a ω φ (N + 1) θ • e_r θ + rPart R₀ a ω φ (N + 1) θ • e_θ θ) -
        rPartDeriv a ω φ (N + 1) θ • u₀‖ ≤
      lam * rPartDeriv a ω φ (N + 1) θ := by
    intro θ hθ
    have hθLR : θ ∈ Set.Icc θ_L θ_R := hsub_Icc hθ
    set rθ := rPart R₀ a ω φ (N + 1) θ
    set r'θ := rPartDeriv a ω φ (N + 1) θ
    set qθ := rθ • e_r θ
    have hr'pos : (1 / 4 : ℝ) * an * ωn < r'θ := hderiv θ hθLR
    have hr'pos0 : 0 < r'θ := lt_trans (by positivity) hr'pos
    have hrθ_pos : 0 < rθ := lt_of_lt_of_le hr_min_pos (hr_bounds (N + 1) θ).1
    have hrθ_le : rθ ≤ r_max := (hr_bounds (N + 1) θ).2
    have hqθ_disk : qθ ∈ disk r_max := mem_disk_polar (le_of_lt hrθ_pos) hrθ_le θ
    -- `|rθ - r₀| ≤ an / 2` because `θ ∈ [θ_a, θ_b]` and `rPart` is strictly increasing.
    have hrθ_sub : |rθ - r₀| ≤ an / 2 := by
      have hlo : rPart R₀ a ω φ (N + 1) θ_a ≤ rθ := hmono.monotoneOn (hθ_inv _ hθa_mem).1 hθLR hθ.1
      have hhi : rθ ≤ rPart R₀ a ω φ (N + 1) θ_b := hmono.monotoneOn hθLR (hθ_inv _ hθb_mem).1 hθ.2
      rw [(hθ_inv _ hθa_mem).2] at hlo
      rw [(hθ_inv _ hθb_mem).2] at hhi
      exact abs_le.2 ⟨by linarith, by linarith⟩
    -- `‖qθ - p₀‖ ≤ an / 2 + 2π r_max / ωn`.
    have hq_diff : ‖qθ - p₀‖ ≤ an / 2 + 2 * Real.pi * r_max / ωn := by
      have hsplit : qθ - p₀ = (rθ - r₀) • e_r θ + r₀ • (e_r θ - e_r θ₀) := by
        simp only [qθ, p₀, sub_smul, smul_sub]
        abel
      rw [hsplit]
      have h1 : ‖(rθ - r₀) • e_r θ‖ ≤ an / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |rθ - r₀| * ‖e_r θ‖ ≤ (an / 2) * 1 :=
              mul_le_mul hrθ_sub (norm_e_r_le θ) (norm_nonneg _) (by positivity)
          _ = an / 2 := mul_one _
      have h2 : ‖r₀ • (e_r θ - e_r θ₀)‖ ≤ 2 * Real.pi * r_max / ωn := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hr_min_pos (hr_bounds N θ₀).1)]
        calc r₀ * ‖e_r θ - e_r θ₀‖ ≤ r_max * (2 * Real.pi / ωn) :=
              mul_le_mul (hr_bounds N θ₀).2 ((norm_e_r_sub_le θ θ₀).trans (hθ_dist θ hθLR))
                (norm_nonneg _) (le_of_lt hr_max_pos)
          _ = 2 * Real.pi * r_max / ωn := by ring
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    -- Rewrite `ψ'(θ)` into three bounded terms.
    have hrew : dΦ qθ (r'θ • e_r θ + rθ • e_θ θ) - r'θ • u₀ =
        r'θ • ((dΦ qθ - dΦ p₀) (e_r θ₀)) +
        r'θ • (dΦ qθ (e_r θ - e_r θ₀)) +
        rθ • (dΦ qθ (e_θ θ)) := by
      simp only [u₀, map_add, map_smul, map_sub, ContinuousLinearMap.sub_apply, smul_sub]
      abel
    rw [hrew]
    have ht1 : ‖r'θ • ((dΦ qθ - dΦ p₀) (e_r θ₀))‖ ≤
        r'θ * (K₂ * (an / 2 + 2 * Real.pi * r_max / ωn)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr'pos0]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hr'pos0)
      calc ‖(dΦ qθ - dΦ p₀) (e_r θ₀)‖
          ≤ ‖dΦ qθ - dΦ p₀‖ * ‖e_r θ₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K₂ * ‖qθ - p₀‖) * 1 :=
            mul_le_mul (hK₂ qθ hqθ_disk p₀ hp₀_disk) (norm_e_r_le θ₀) (norm_nonneg _) (by positivity)
        _ = K₂ * ‖qθ - p₀‖ := mul_one _
        _ ≤ K₂ * (an / 2 + 2 * Real.pi * r_max / ωn) := mul_le_mul_of_nonneg_left hq_diff hK₂_nonneg
    have ht2 : ‖r'θ • (dΦ qθ (e_r θ - e_r θ₀))‖ ≤ r'θ * (K₁ * (2 * Real.pi / ωn)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr'pos0]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hr'pos0)
      calc ‖dΦ qθ (e_r θ - e_r θ₀)‖
          ≤ ‖dΦ qθ‖ * ‖e_r θ - e_r θ₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K₁ * (2 * Real.pi / ωn) :=
            mul_le_mul (hK₁ qθ hqθ_disk) ((norm_e_r_sub_le θ θ₀).trans (hθ_dist θ hθLR))
              (norm_nonneg _) hK₁_nonneg
    have ht3 : ‖rθ • (dΦ qθ (e_θ θ))‖ ≤ r'θ * (K₁ * (4 * r_max / (an * ωn))) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrθ_pos]
      have hinv : rθ ≤ r'θ * (4 * r_max / (an * ωn)) := by
        have h1 : (1 / 4 : ℝ) * (an * ωn) * (4 * r_max / (an * ωn)) = r_max := by
          field_simp [ne_of_gt han, ne_of_gt hωn]
        have h2 : (1 / 4 : ℝ) * (an * ωn) * (4 * r_max / (an * ωn)) ≤
            r'θ * (4 * r_max / (an * ωn)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      calc rθ * ‖dΦ qθ (e_θ θ)‖
          ≤ rθ * (‖dΦ qθ‖ * ‖e_θ θ‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (le_of_lt hrθ_pos)
        _ ≤ rθ * (K₁ * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hK₁ qθ hqθ_disk) (norm_e_θ_le θ) (norm_nonneg _) hK₁_nonneg)
              (le_of_lt hrθ_pos)
        _ = K₁ * rθ := by ring
        _ ≤ K₁ * (r'θ * (4 * r_max / (an * ωn))) := mul_le_mul_of_nonneg_left hinv hK₁_nonneg
        _ = r'θ * (K₁ * (4 * r_max / (an * ωn))) := by ring
    set v1 := r'θ • ((dΦ qθ - dΦ p₀) (e_r θ₀))
    set v2 := r'θ • (dΦ qθ (e_r θ - e_r θ₀))
    set v3 := rθ • (dΦ qθ (e_θ θ))
    have htri : ‖v1 + v2 + v3‖ ≤ ‖v1‖ + ‖v2‖ + ‖v3‖ :=
      (norm_add_le (v1 + v2) v3).trans (add_le_add (norm_add_le v1 v2) le_rfl)
    have hsum_le : ‖v1‖ + ‖v2‖ + ‖v3‖ ≤
        r'θ * (K₂ * (an / 2 + 2 * Real.pi * r_max / ωn)) +
        r'θ * (K₁ * (2 * Real.pi / ωn)) +
        r'θ * (K₁ * (4 * r_max / (an * ωn))) :=
      add_le_add (add_le_add ht1 ht2) ht3
    have hlam_eq : r'θ * (K₂ * (an / 2 + 2 * Real.pi * r_max / ωn)) +
        r'θ * (K₁ * (2 * Real.pi / ωn)) +
        r'θ * (K₁ * (4 * r_max / (an * ωn))) = lam * r'θ := by
      dsimp [lam]; ring
    exact htri.trans (hsum_le.trans (le_of_eq hlam_eq))
  -- Monotonicity of `lam * r_{N+1} ± ψ.1` and `lam * r_{N+1} ± ψ.2` on `[θ_a, θ_b]`.
  have hmono_coord : ∀ (proj : Pt →L[ℝ] ℝ), (∀ p : Pt, |proj p| ≤ ‖p‖) →
      ∀ θ₁ ∈ Set.Icc θ_a θ_b, ∀ θ₂ ∈ Set.Icc θ_a θ_b, θ₁ ≤ θ₂ →
        |proj (ψ θ₂) - proj (ψ θ₁)| ≤
          lam * (rPart R₀ a ω φ (N + 1) θ₂ - rPart R₀ a ω φ (N + 1) θ₁) := by
    intro proj hproj θ₁ hθ₁ θ₂ hθ₂ h12
    have hpos_sub : MonotoneOn (fun θ => lam * rPart R₀ a ω φ (N + 1) θ - proj (ψ θ)) (Set.Icc θ_a θ_b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc θ_a θ_b) ?_ ?_ ?_
      · intro θ _
        exact ((hasDerivAt_rPart R₀ a ω φ (N + 1) θ).const_mul lam).sub
          (proj.hasFDerivAt.comp_hasDerivAt θ (hψ_deriv θ)) |>.continuousAt.continuousWithinAt
      · intro θ _
        exact (((hasDerivAt_rPart R₀ a ω φ (N + 1) θ).const_mul lam).sub
          (proj.hasFDerivAt.comp_hasDerivAt θ (hψ_deriv θ))).differentiableAt.differentiableWithinAt
      · intro θ hθ
        have hθ' : θ ∈ Set.Icc θ_a θ_b := interior_subset hθ
        have hd : HasDerivAt (fun t => lam * rPart R₀ a ω φ (N + 1) t - proj (ψ t))
            (lam * rPartDeriv a ω φ (N + 1) θ -
              proj (dΦ (rPart R₀ a ω φ (N + 1) θ • e_r θ)
                (rPartDeriv a ω φ (N + 1) θ • e_r θ + rPart R₀ a ω φ (N + 1) θ • e_θ θ) -
                rPartDeriv a ω φ (N + 1) θ • u₀)) θ :=
          ((hasDerivAt_rPart R₀ a ω φ (N + 1) θ).const_mul lam).sub
            (proj.hasFDerivAt.comp_hasDerivAt θ (hψ_deriv θ))
        rw [hd.deriv]
        have hb := hψ'_bound θ hθ'
        have hp := (abs_le.1 ((hproj _).trans hb)).2
        linarith
    have hpos_add : MonotoneOn (fun θ => lam * rPart R₀ a ω φ (N + 1) θ + proj (ψ θ)) (Set.Icc θ_a θ_b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc θ_a θ_b) ?_ ?_ ?_
      · intro θ _
        exact ((hasDerivAt_rPart R₀ a ω φ (N + 1) θ).const_mul lam).add
          (proj.hasFDerivAt.comp_hasDerivAt θ (hψ_deriv θ)) |>.continuousAt.continuousWithinAt
      · intro θ _
        exact (((hasDerivAt_rPart R₀ a ω φ (N + 1) θ).const_mul lam).add
          (proj.hasFDerivAt.comp_hasDerivAt θ (hψ_deriv θ))).differentiableAt.differentiableWithinAt
      · intro θ hθ
        have hθ' : θ ∈ Set.Icc θ_a θ_b := interior_subset hθ
        have hd : HasDerivAt (fun t => lam * rPart R₀ a ω φ (N + 1) t + proj (ψ t))
            (lam * rPartDeriv a ω φ (N + 1) θ +
              proj (dΦ (rPart R₀ a ω φ (N + 1) θ • e_r θ)
                (rPartDeriv a ω φ (N + 1) θ • e_r θ + rPart R₀ a ω φ (N + 1) θ • e_θ θ) -
                rPartDeriv a ω φ (N + 1) θ • u₀)) θ :=
          ((hasDerivAt_rPart R₀ a ω φ (N + 1) θ).const_mul lam).add
            (proj.hasFDerivAt.comp_hasDerivAt θ (hψ_deriv θ))
        rw [hd.deriv]
        have hb := hψ'_bound θ hθ'
        have hp := (abs_le.1 ((hproj _).trans hb)).1
        linarith
    have hle1 := hpos_sub hθ₁ hθ₂ h12
    have hle2 := hpos_add hθ₁ hθ₂ h12
    rw [abs_le]
    constructor <;> linarith
  -- Conclude Lipschitz bound for `E(s) = ψ(θ_inv s)`.
  have hE_eq : ∀ s ∈ Set.Icc (-(an / 2)) (an / 2),
      C s - Φ p₀ - s • u₀ = ψ (θ_inv s) := by
    intro s hs
    have hr := (hθ_inv s hs).2
    dsimp only [C, ψ]
    rw [hr]
    change Φ ((r₀ + s) • e_r (θ_inv s)) - Φ p₀ - s • u₀ =
      Φ ((r₀ + s) • e_r (θ_inv s)) - Φ p₀ - (r₀ + s - r₀) • u₀
    rw [add_sub_cancel_left]
  have hLip_le : ∀ s₁ ∈ Set.Icc (-(an / 2)) (an / 2), ∀ s₂ ∈ Set.Icc (-(an / 2)) (an / 2),
      s₁ ≤ s₂ → ‖(C s₁ - Φ p₀ - s₁ • u₀) - (C s₂ - Φ p₀ - s₂ • u₀)‖ ≤ lam * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂ hle
    rw [hE_eq s₁ hs₁, hE_eq s₂ hs₂, norm_sub_rev, norm_pt_eq]
    have hθ1_mem : θ_inv s₁ ∈ Set.Icc θ_a θ_b :=
      ⟨hθ_inv_mono.monotoneOn hθa_mem hs₁ hs₁.1, hθ_inv_mono.monotoneOn hs₁ hθb_mem hs₁.2⟩
    have hθ2_mem : θ_inv s₂ ∈ Set.Icc θ_a θ_b :=
      ⟨hθ_inv_mono.monotoneOn hθa_mem hs₂ hs₂.1, hθ_inv_mono.monotoneOn hs₂ hθb_mem hs₂.2⟩
    have hθ12 : θ_inv s₁ ≤ θ_inv s₂ := hθ_inv_mono.monotoneOn hs₁ hs₂ hle
    have hdiff_r : rPart R₀ a ω φ (N + 1) (θ_inv s₂) - rPart R₀ a ω φ (N + 1) (θ_inv s₁) = |s₁ - s₂| := by
      rw [(hθ_inv s₂ hs₂).2, (hθ_inv s₁ hs₁).2]
      have : |s₁ - s₂| = s₂ - s₁ := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      linarith
    have h1 := hmono_coord (ContinuousLinearMap.fst ℝ ℝ ℝ) abs_fst_le_norm
      (θ_inv s₁) hθ1_mem (θ_inv s₂) hθ2_mem hθ12
    have h2 := hmono_coord (ContinuousLinearMap.snd ℝ ℝ ℝ) abs_snd_le_norm
      (θ_inv s₁) hθ1_mem (θ_inv s₂) hθ2_mem hθ12
    rw [hdiff_r] at h1 h2
    exact max_le h1 h2
  intro s₁ hs₁ s₂ hs₂
  rcases le_total s₁ s₂ with hle | hge
  · exact hLip_le s₁ hs₁ s₂ hs₂ hle
  · rw [norm_sub_rev, abs_sub_comm]
    exact hLip_le s₂ hs₂ s₁ hs₁ hge

/-! ## Theorem 1: Radial Picket-Fence Theorem for Lacunary Polar Weierstrass Curves -/

/-- State maintained across the inductive step `N ≥ N₀` in Theorem 1. -/
structure Boss1State (R₀ : ℝ) (a : ℕ → ℝ) (ω : ℕ → ℕ) (φ : ℕ → ℝ)
    (Φ : Pt → Pt) (dΦ : Pt → (Pt →L[ℝ] Pt)) (N : ℕ) where
  θ : Fin 4 → ℝ
  hSq : F (fun k => Φ (rPart R₀ a ω φ N (θ k) • e_r (θ k))) = 0
  L_equiv : Vec4 ≃L[ℝ] Vec4
  hL_eq : (L_equiv : Vec4 →L[ℝ] Vec4) =
    L_op (fun k => dΦ (rPart R₀ a ω φ N (θ k) • e_r (θ k)) (e_r (θ k)))

/-- **Theorem 3.1 (Radial Picket-Fence Theorem / Boss #1)**:
Under the lacunary picket-fence hypotheses of Section 3 of the paper, the limit curve
`γ(θ) = Φ(r(θ) e_r(θ))` admits a non-degenerate inscribed square `Q_∞ = (γ(θ_∞ 0), …, γ(θ_∞ 3))`
of `ℓ^∞`-side length at least `s₀ / 2 > 0`. -/
theorem theorem_boss1_radial_picket
    {R₀ : ℝ} {a : ℕ → ℝ} {ω : ℕ → ℕ} {φ : ℕ → ℝ}
    (ha_pos : ∀ n ≥ 1, 0 < a n) (hω_pos : ∀ n ≥ 1, 0 < ω n)
    (ha_sum : Summable (fun n : ℕ => a (n + 1)))
    {r_min r_max : ℝ} (hr_min_def : r_min = R₀ - ∑' n : ℕ, a (n + 1))
    (hr_max_def : r_max = R₀ + ∑' n : ℕ, a (n + 1))
    (hr_min_pos : 0 < r_min)
    {Φ : Pt → Pt} {dΦ : Pt → (Pt →L[ℝ] Pt)} {K₁ K₂ K_Lip : ℝ}
    (hK₁_nonneg : 0 ≤ K₁) (hK₂_nonneg : 0 ≤ K₂) (hKLip_nonneg : 0 ≤ K_Lip)
    (hΦ : ∀ p, HasFDerivAt Φ (dΦ p) p)
    (hK₁ : ∀ p ∈ disk r_max, ‖dΦ p‖ ≤ K₁)
    (hK₂ : ∀ p ∈ disk r_max, ∀ q ∈ disk r_max, ‖dΦ p - dΦ q‖ ≤ K₂ * ‖p - q‖)
    (hKLip : ∀ r₁ ∈ Set.Icc r_min r_max, ∀ r₂ ∈ Set.Icc r_min r_max, ∀ θ₁ θ₂ : ℝ,
      ‖dΦ (r₁ • e_r θ₁) (e_r θ₁) - dΦ (r₂ • e_r θ₂) (e_r θ₂)‖ ≤ K_Lip * (|r₁ - r₂| + |θ₁ - θ₂|))
    -- Base square at step `N₀`
    (N₀ : ℕ) (θ₀ : Fin 4 → ℝ)
    (hQ₀ : F (fun k => Φ (rPart R₀ a ω φ N₀ (θ₀ k) • e_r (θ₀ k))) = 0)
    (L₀ : Vec4 ≃L[ℝ] Vec4)
    (hL₀_eq : (L₀ : Vec4 →L[ℝ] Vec4) =
      L_op (fun k => dΦ (rPart R₀ a ω φ N₀ (θ₀ k) • e_r (θ₀ k)) (e_r (θ₀ k))))
    {C₀ s₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hL₀_inv : ‖(L₀.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C₀)
    (hs₀_def : s₀ = ‖Φ (rPart R₀ a ω φ N₀ (θ₀ 1) • e_r (θ₀ 1)) -
                     Φ (rPart R₀ a ω φ N₀ (θ₀ 0) • e_r (θ₀ 0))‖)
    (hs₀_pos : 0 < s₀)
    -- Stepwise parameters for `N ≥ N₀ + 1`
    (h_step : ∀ N ≥ N₀,
      let an := a (N + 1)
      let ωn := (ω (N + 1) : ℝ)
      let η := 2 * Real.pi * K₁ * r_max / ωn
      let ρ := 16 * C₀ * η
      let lam := K₂ * (an / 2 + 2 * Real.pi * r_max / ωn) +
                 K₁ * (2 * Real.pi / ωn + 4 * r_max / (an * ωn))
      2 * Real.pi * MBound a ω N / (an * ωn) ≤ 1 / 4 ∧
      ρ ≤ an / 2 ∧
      8 * C₀ * lam ≤ 1 / 2)
    -- Summability & tail bounds for `m ≥ 0` corresponding to `N = N₀ + m + 1`
    (h_sum_Δ :
      let Δ : ℕ → ℝ := fun m =>
        let N := N₀ + m
        let an := a (N + 1)
        let ωn := (ω (N + 1) : ℝ)
        let η := 2 * Real.pi * K₁ * r_max / ωn
        let ρ := 16 * C₀ * η
        let lam := K₂ * (an / 2 + 2 * Real.pi * r_max / ωn) +
                   K₁ * (2 * Real.pi / ωn + 4 * r_max / (an * ωn))
        (K₁ + lam) * ρ + η
      Summable Δ ∧ ∑' m : ℕ, Δ m < s₀ / 4)
    (h_sum_L :
      let δL : ℕ → ℝ := fun m =>
        let N := N₀ + m
        let ωn := (ω (N + 1) : ℝ)
        let η := 2 * Real.pi * K₁ * r_max / ωn
        let ρ := 16 * C₀ * η
        4 * K_Lip * (ρ + 2 * Real.pi / ωn)
      Summable δL ∧ (∑' m : ℕ, δL m) * C₀ ≤ 1 / 2)
    (h_sum_ω : Summable (fun m : ℕ => 2 * Real.pi / (ω (N₀ + m + 1) : ℝ))) :
    ∃ θ_inf : Fin 4 → ℝ,
      let Q_inf : Quad := fun k => Φ (rLim R₀ a ω φ (θ_inf k) • e_r (θ_inf k))
      F Q_inf = 0 ∧ s₀ / 2 ≤ ‖Q_inf 1 - Q_inf 0‖ := by
  have ha_nonneg : ∀ n ≥ 1, 0 ≤ a n := fun n hn => le_of_lt (ha_pos n hn)
  have hsum_nonneg : 0 ≤ ∑' n : ℕ, a (n + 1) :=
    tsum_nonneg (fun n => ha_nonneg (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
  have hr_max_pos : 0 < r_max := by linarith
  have hr_bounds : ∀ M θ, r_min ≤ rPart R₀ a ω φ M θ ∧ rPart R₀ a ω φ M θ ≤ r_max := by
    intro M θ
    rw [hr_min_def, hr_max_def]
    exact rPart_bounds ha_nonneg ha_sum M θ
  -- Define step error sequences indexed by `m : ℕ` (representing step `N₀ + m → N₀ + m + 1`).
  let ηSeq : ℕ → ℝ := fun m => 2 * Real.pi * K₁ * r_max / (ω (N₀ + m + 1) : ℝ)
  let ρSeq : ℕ → ℝ := fun m => 16 * C₀ * ηSeq m
  let lamSeq : ℕ → ℝ := fun m =>
    let an := a (N₀ + m + 1)
    let ωn := (ω (N₀ + m + 1) : ℝ)
    K₂ * (an / 2 + 2 * Real.pi * r_max / ωn) + K₁ * (2 * Real.pi / ωn + 4 * r_max / (an * ωn))
  let ΔSeq : ℕ → ℝ := fun m => (K₁ + lamSeq m) * ρSeq m + ηSeq m
  let δLSeq : ℕ → ℝ := fun m => 4 * K_Lip * (ρSeq m + 2 * Real.pi / (ω (N₀ + m + 1) : ℝ))
  have hΔ_nonneg : ∀ m, 0 ≤ ΔSeq m := by
    intro m
    have han : 0 < a (N₀ + m + 1) := ha_pos _ (Nat.succ_le_succ (Nat.zero_le _))
    have hωn : (0 : ℝ) < (ω (N₀ + m + 1) : ℝ) := Nat.cast_pos.2 (hω_pos _ (Nat.succ_le_succ (Nat.zero_le _)))
    have hη0 : 0 ≤ ηSeq m := by dsimp [ηSeq]; positivity
    have hρ0 : 0 ≤ ρSeq m := by dsimp [ρSeq]; positivity
    have hlam0 : 0 ≤ lamSeq m := by dsimp [lamSeq]; positivity
    dsimp [ΔSeq]; positivity
  have hδL_nonneg : ∀ m, 0 ≤ δLSeq m := by
    intro m
    have hωn : (0 : ℝ) < (ω (N₀ + m + 1) : ℝ) := Nat.cast_pos.2 (hω_pos _ (Nat.succ_le_succ (Nat.zero_le _)))
    have hη0 : 0 ≤ ηSeq m := by dsimp [ηSeq]; positivity
    have hρ0 : 0 ≤ ρSeq m := by dsimp [ρSeq]; positivity
    dsimp [δLSeq]; positivity
  -- Inductive step invariant at offset `m : ℕ` (step `N = N₀ + m`).
  let Inv (m : ℕ) :=
    { st : Boss1State R₀ a ω φ Φ dΦ (N₀ + m) //
      ‖(st.L_equiv : Vec4 →L[ℝ] Vec4) - (L₀ : Vec4 →L[ℝ] Vec4)‖ ≤
        ∑ j ∈ Finset.range m, δLSeq j ∧
      ‖(st.L_equiv.symm : Vec4 →L[ℝ] Vec4)‖ ≤ 2 * C₀ }
  -- Base case `m = 0`.
  let base : Inv 0 :=
    ⟨{ θ := θ₀
       hSq := hQ₀
       L_equiv := L₀
       hL_eq := hL₀_eq },
     by simp, by linarith⟩
  -- Inductive step `m → m + 1` with explicit vertex/angle shift bounds.
  have hstep : ∀ (m : ℕ) (cur : Inv m),
      ∃ next : Inv (m + 1),
        (∀ k : Fin 4,
          ‖Φ (rPart R₀ a ω φ (N₀ + m + 1) (next.1.θ k) • e_r (next.1.θ k)) -
           Φ (rPart R₀ a ω φ (N₀ + m) (cur.1.θ k) • e_r (cur.1.θ k))‖ ≤ ΔSeq m) ∧
        (∀ k : Fin 4, |next.1.θ k - cur.1.θ k| ≤ 2 * Real.pi / (ω (N₀ + m + 1) : ℝ)) := by
    intro m cur
    set N := N₀ + m
    have hN : N ≥ N₀ := Nat.le_add_right N₀ m
    obtain ⟨hlac, hρ_le, hlam_le⟩ := h_step N hN
    -- Step 1: build the 4 monotone radial needles.
    have hneedles : ∀ k : Fin 4,
        ∃ (θ_L θ_R : ℝ) (θ_inv : ℝ → ℝ),
          θ_L < θ_R ∧
          (∀ θ ∈ Set.Icc θ_L θ_R, |θ - cur.1.θ k| ≤ 2 * Real.pi / (ω (N + 1) : ℝ)) ∧
          (∀ θ ∈ Set.Icc θ_L θ_R, (1 / 4 : ℝ) * a (N + 1) * (ω (N + 1) : ℝ) < rPartDeriv a ω φ (N + 1) θ) ∧
          StrictMonoOn (rPart R₀ a ω φ (N + 1)) (Set.Icc θ_L θ_R) ∧
          (∀ s ∈ Set.Icc (-(a (N + 1) / 2)) (a (N + 1) / 2),
            θ_inv s ∈ Set.Icc θ_L θ_R ∧
            rPart R₀ a ω φ (N + 1) (θ_inv s) = rPart R₀ a ω φ N (cur.1.θ k) + s) ∧
          StrictMonoOn θ_inv (Set.Icc (-(a (N + 1) / 2)) (a (N + 1) / 2)) :=
      fun k => exists_monotone_radial_needle ha_pos hω_pos N (cur.1.θ k) hlac
    choose θ_L θ_R θ_inv hLR hdist hder hmono hinv hinv_mono using hneedles
    -- Step 2: apply error & Lipschitz estimates to each of the 4 arcs.
    let Qcur : Quad := fun k => Φ (rPart R₀ a ω φ N (cur.1.θ k) • e_r (cur.1.θ k))
    let ucur : Quad := fun k => dΦ (rPart R₀ a ω φ N (cur.1.θ k) • e_r (cur.1.θ k)) (e_r (cur.1.θ k))
    let Ck : Fin 4 → ℝ → Pt := fun k s =>
      Φ ((rPart R₀ a ω φ N (cur.1.θ k) + s) • e_r (θ_inv k s))
    have hE_all : ∀ k : Fin 4,
        ‖Ck k 0 - Qcur k‖ ≤ ηSeq m ∧
        ∀ s₁ ∈ Set.Icc (-(a (N + 1) / 2)) (a (N + 1) / 2),
        ∀ s₂ ∈ Set.Icc (-(a (N + 1) / 2)) (a (N + 1) / 2),
          ‖(Ck k s₁ - Qcur k - s₁ • ucur k) - (Ck k s₂ - Qcur k - s₂ • ucur k)‖ ≤
            lamSeq m * |s₁ - s₂| := fun k =>
      radial_needle_error_and_lipschitz ha_pos hω_pos ha_sum hr_min_def hr_max_def hr_min_pos
        hK₁_nonneg hK₂_nonneg hΦ hK₁ hK₂ (hdist k) (hder k) (hmono k) (hinv k) (hinv_mono k)
    -- Step 3: apply Lemma 2.1 (`lemma_transverse_contraction`) with `C_L = 2 * C₀`.
    have han : 0 < a (N + 1) := ha_pos (N + 1) (Nat.succ_le_succ (Nat.zero_le N))
    have hωn : (0 : ℝ) < (ω (N + 1) : ℝ) := Nat.cast_pos.2 (hω_pos (N + 1) (Nat.succ_le_succ (Nat.zero_le N)))
    have hη0 : 0 ≤ ηSeq m := by dsimp [ηSeq]; positivity
    have hlam0 : 0 ≤ lamSeq m := by dsimp [lamSeq]; positivity
    have h_contr : 4 * (2 * C₀) * lamSeq m ≤ 1 / 2 := by
      have : 4 * (2 * C₀) * lamSeq m = 8 * C₀ * lamSeq m := by ring
      rw [this]; exact hlam_le
    have h_rad : 8 * (2 * C₀) * ηSeq m ≤ a (N + 1) / 2 := by
      have : 8 * (2 * C₀) * ηSeq m = ρSeq m := by dsimp [ρSeq]; ring
      rw [this]; exact hρ_le
    obtain ⟨sStar, hs_norm, hF_next, _⟩ := lemma_transverse_contraction
      Qcur ucur cur.1.hSq cur.1.L_equiv cur.1.hL_eq
      (C_L := 2 * C₀) (h := a (N + 1) / 2) (η := ηSeq m) (lam := lamSeq m)
      (by positivity) cur.2.2 hη0 hlam0 Ck
      (fun k => (hE_all k).1) (fun k => (hE_all k).2) h_contr h_rad
    have hs_ρ : ‖sStar‖ ≤ ρSeq m := by
      have : 8 * (2 * C₀) * ηSeq m = ρSeq m := by dsimp [ρSeq]; ring
      rwa [← this]
    let θ_next : Fin 4 → ℝ := fun k => θ_inv k (sStar k)
    have hs_mem : ∀ k, sStar k ∈ Set.Icc (-(a (N + 1) / 2)) (a (N + 1) / 2) := by
      intro k
      have habs : |sStar k| ≤ ρSeq m := (norm_vec4_le_iff (by dsimp [ρSeq]; positivity)).1 hs_ρ k
      exact abs_le.1 (habs.trans hρ_le)
    have hr_next_eq : ∀ k, rPart R₀ a ω φ (N + 1) (θ_next k) = rPart R₀ a ω φ N (cur.1.θ k) + sStar k :=
      fun k => (hinv k (sStar k) (hs_mem k)).2
    have hQnext_eq : (fun k => Φ (rPart R₀ a ω φ (N + 1) (θ_next k) • e_r (θ_next k))) =
        (fun k => Ck k (sStar k)) := by
      ext k <;> simp [Ck, θ_next, hr_next_eq k]
    have hSq_next : F (fun k => Φ (rPart R₀ a ω φ (N + 1) (θ_next k) • e_r (θ_next k))) = 0 := by
      rw [hQnext_eq]; exact hF_next
    -- Angle shift bound.
    have hθ_shift : ∀ k, |θ_next k - cur.1.θ k| ≤ 2 * Real.pi / (ω (N + 1) : ℝ) :=
      fun k => hdist k (θ_next k) (hinv k (sStar k) (hs_mem k)).1
    -- Vertex shift bound `≤ ΔSeq m`.
    have hP_shift : ∀ k,
        ‖Φ (rPart R₀ a ω φ (N + 1) (θ_next k) • e_r (θ_next k)) -
         Φ (rPart R₀ a ω φ N (cur.1.θ k) • e_r (cur.1.θ k))‖ ≤ ΔSeq m := by
      intro k
      have heq_pt : Φ (rPart R₀ a ω φ (N + 1) (θ_next k) • e_r (θ_next k)) -
          Φ (rPart R₀ a ω φ N (cur.1.θ k) • e_r (cur.1.θ k)) =
          sStar k • ucur k + ((Ck k (sStar k) - Qcur k - sStar k • ucur k) -
            (Ck k 0 - Qcur k - (0 : ℝ) • ucur k)) + (Ck k 0 - Qcur k) := by
        have h1 : Φ (rPart R₀ a ω φ (N + 1) (θ_next k) • e_r (θ_next k)) = Ck k (sStar k) := by
          simp [Ck, θ_next, hr_next_eq k]
        rw [h1]
        change Ck k (sStar k) - Qcur k = _
        simp only [zero_smul, sub_zero]
        abel
      rw [heq_pt]
      have hsk_le : |sStar k| ≤ ρSeq m :=
        (norm_vec4_le_iff (by dsimp [ρSeq]; positivity)).1 hs_ρ k
      have hpk_disk : rPart R₀ a ω φ N (cur.1.θ k) • e_r (cur.1.θ k) ∈ disk r_max :=
        mem_disk_polar (le_of_lt (lt_of_lt_of_le hr_min_pos (hr_bounds N (cur.1.θ k)).1))
          (hr_bounds N (cur.1.θ k)).2 (cur.1.θ k)
      have hu_le : ‖ucur k‖ ≤ K₁ := by
        calc ‖dΦ (rPart R₀ a ω φ N (cur.1.θ k) • e_r (cur.1.θ k)) (e_r (cur.1.θ k))‖
            ≤ ‖dΦ (rPart R₀ a ω φ N (cur.1.θ k) • e_r (cur.1.θ k))‖ * ‖e_r (cur.1.θ k)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ K₁ * 1 := mul_le_mul (hK₁ _ hpk_disk) (norm_e_r_le _) (norm_nonneg _) hK₁_nonneg
          _ = K₁ := mul_one _
      have ht1 : ‖sStar k • ucur k‖ ≤ K₁ * ρSeq m := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |sStar k| * ‖ucur k‖ ≤ ρSeq m * K₁ :=
              mul_le_mul hsk_le hu_le (norm_nonneg _) (by dsimp [ρSeq]; positivity)
          _ = K₁ * ρSeq m := mul_comm _ _
      have ht2 : ‖(Ck k (sStar k) - Qcur k - sStar k • ucur k) -
          (Ck k 0 - Qcur k - (0 : ℝ) • ucur k)‖ ≤ lamSeq m * ρSeq m := by
        have h0_mem : (0 : ℝ) ∈ Set.Icc (-(a (N + 1) / 2)) (a (N + 1) / 2) :=
          ⟨by linarith, by linarith⟩
        have hlip := (hE_all k).2 (sStar k) (hs_mem k) 0 h0_mem
        rw [sub_zero] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left hsk_le hlam0)
      have ht3 : ‖Ck k 0 - Qcur k‖ ≤ ηSeq m := (hE_all k).1
      set w1 := sStar k • ucur k
      set w2 := (Ck k (sStar k) - Qcur k - sStar k • ucur k) - (Ck k 0 - Qcur k - (0 : ℝ) • ucur k)
      set w3 := Ck k 0 - Qcur k
      have htri : ‖w1 + w2 + w3‖ ≤ ‖w1‖ + ‖w2‖ + ‖w3‖ :=
        (norm_add_le (w1 + w2) w3).trans (add_le_add (norm_add_le w1 w2) le_rfl)
      have hsum_le : ‖w1‖ + ‖w2‖ + ‖w3‖ ≤ K₁ * ρSeq m + lamSeq m * ρSeq m + ηSeq m :=
        add_le_add (add_le_add ht1 ht2) ht3
      have hΔeq : K₁ * ρSeq m + lamSeq m * ρSeq m + ηSeq m = ΔSeq m := by dsimp [ΔSeq]; ring
      exact htri.trans (hsum_le.trans (le_of_eq hΔeq))
    -- Operator drift bound `‖L_next - L_cur‖ ≤ δLSeq m` and Neumann stability.
    let unext : Quad := fun k => dΦ (rPart R₀ a ω φ (N + 1) (θ_next k) • e_r (θ_next k)) (e_r (θ_next k))
    have hL_step : ‖L_op unext - L_op ucur‖ ≤ δLSeq m := by
      have hu_diff : ‖unext - ucur‖ ≤ K_Lip * (ρSeq m + 2 * Real.pi / (ω (N + 1) : ℝ)) := by
        rw [pi_norm_le_iff_of_nonneg (by
          have hρ0 : 0 ≤ ρSeq m := by dsimp [ρSeq]; positivity
          positivity)]
        intro k
        have hk := hKLip
          (rPart R₀ a ω φ (N + 1) (θ_next k)) (hr_bounds (N + 1) (θ_next k))
          (rPart R₀ a ω φ N (cur.1.θ k)) (hr_bounds N (cur.1.θ k))
          (θ_next k) (cur.1.θ k)
        have hrdiff : |rPart R₀ a ω φ (N + 1) (θ_next k) - rPart R₀ a ω φ N (cur.1.θ k)| ≤ ρSeq m := by
          rw [hr_next_eq k]
          simpa using (norm_vec4_le_iff (by dsimp [ρSeq]; positivity)).1 hs_ρ k
        calc ‖(unext - ucur) k‖ ≤ K_Lip * (|rPart R₀ a ω φ (N + 1) (θ_next k) -
              rPart R₀ a ω φ N (cur.1.θ k)| + |θ_next k - cur.1.θ k|) := hk
          _ ≤ K_Lip * (ρSeq m + 2 * Real.pi / (ω (N + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left (add_le_add hrdiff (hθ_shift k)) hKLip_nonneg
      calc ‖L_op unext - L_op ucur‖ ≤ 4 * ‖unext - ucur‖ := norm_L_op_sub_le unext ucur
        _ ≤ 4 * (K_Lip * (ρSeq m + 2 * Real.pi / (ω (N + 1) : ℝ))) := by linarith
        _ = δLSeq m := by dsimp [δLSeq]; ring
    have hL_tot : ‖L_op unext - (L₀ : Vec4 →L[ℝ] Vec4)‖ ≤ ∑ j ∈ Finset.range (m + 1), δLSeq j := by
      rw [Finset.sum_range_succ]
      have hcurL : (cur.1.L_equiv : Vec4 →L[ℝ] Vec4) = L_op ucur := cur.1.hL_eq
      calc ‖L_op unext - (L₀ : Vec4 →L[ℝ] Vec4)‖
          = ‖(L_op unext - L_op ucur) + ((cur.1.L_equiv : Vec4 →L[ℝ] Vec4) - (L₀ : Vec4 →L[ℝ] Vec4))‖ := by
            rw [hcurL]; abel_nf
        _ ≤ ‖L_op unext - L_op ucur‖ + ‖(cur.1.L_equiv : Vec4 →L[ℝ] Vec4) - (L₀ : Vec4 →L[ℝ] Vec4)‖ :=
            norm_add_le _ _
        _ ≤ δLSeq m + ∑ j ∈ Finset.range m, δLSeq j := add_le_add hL_step cur.2.1
        _ = (∑ j ∈ Finset.range m, δLSeq j) + δLSeq m := add_comm _ _
    have hL_neumann_cond : ‖L_op unext - (L₀ : Vec4 →L[ℝ] Vec4)‖ * C₀ ≤ 1 / 2 := by
      have hsum_le : ∑ j ∈ Finset.range (m + 1), δLSeq j ≤ ∑' j : ℕ, δLSeq j :=
        h_sum_L.1.sum_le_tsum (Finset.range (m + 1)) (fun j _ => hδL_nonneg j)
      calc ‖L_op unext - (L₀ : Vec4 →L[ℝ] Vec4)‖ * C₀
          ≤ (∑ j ∈ Finset.range (m + 1), δLSeq j) * C₀ :=
            mul_le_mul_of_nonneg_right hL_tot (le_of_lt hC₀_pos)
        _ ≤ (∑' j : ℕ, δLSeq j) * C₀ :=
            mul_le_mul_of_nonneg_right hsum_le (le_of_lt hC₀_pos)
        _ ≤ 1 / 2 := h_sum_L.2
    obtain ⟨L_next, hL_next_eq, hL_next_inv⟩ :=
      neumann_inv_bound L₀ (L_op unext) (le_of_lt hC₀_pos) hL₀_inv hL_neumann_cond
    refine ⟨⟨{ θ := θ_next, hSq := hSq_next, L_equiv := L_next, hL_eq := hL_next_eq },
      ⟨by rw [hL_next_eq]; exact hL_tot, hL_next_inv⟩⟩, hP_shift, hθ_shift⟩
  -- Recursively extract the sequence `seq : (m : ℕ) → Inv m`.
  choose stepFn hstep_P hstep_θ using hstep
  let seq : (m : ℕ) → Inv m := fun m => Nat.rec base (fun k cur => stepFn k cur) m
  let θSeq : ℕ → (Fin 4 → ℝ) := fun m => (seq m).1.θ
  let PSeq : ℕ → Quad := fun m k => Φ (rPart R₀ a ω φ (N₀ + m) (θSeq m k) • e_r (θSeq m k))
  have hP_step : ∀ m k, ‖PSeq (m + 1) k - PSeq m k‖ ≤ ΔSeq m := fun m k => hstep_P m (seq m) k
  have hθ_step : ∀ m k, |θSeq (m + 1) k - θSeq m k| ≤ 2 * Real.pi / (ω (N₀ + m + 1) : ℝ) :=
    fun m k => hstep_θ m (seq m) k
  -- Step 4: Cauchy convergence of `θSeq · k` and `PSeq · k`.
  have hθ_cauchy : ∀ k : Fin 4, CauchySeq (fun m => θSeq m k) := fun k =>
    cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun _ => dist_nonneg)
      (fun m => by
        rw [Real.dist_eq, abs_sub_comm]
        exact hθ_step m k) h_sum_ω)
  have hθ_conv : ∀ k : Fin 4, ∃ θ_lim : ℝ, Filter.Tendsto (fun m => θSeq m k) Filter.atTop (nhds θ_lim) :=
    fun k => cauchySeq_tendsto_of_complete (hθ_cauchy k)
  choose θ_inf hθ_inf using hθ_conv
  let Q_inf : Quad := fun k => Φ (rLim R₀ a ω φ (θ_inf k) • e_r (θ_inf k))
  -- Prove `PSeq m → Q_inf`.
  have hP_conv_k : ∀ k : Fin 4, Filter.Tendsto (fun m => PSeq m k) Filter.atTop (nhds (Q_inf k)) := by
    intro k
    have hr_conv : Filter.Tendsto (fun m => rPart R₀ a ω φ (N₀ + m) (θSeq m k)) Filter.atTop
        (nhds (rLim R₀ a ω φ (θ_inf k))) := by
      -- Shift index by `N₀`: define `θ' n = if n < N₀ then θ_inf k else θSeq (n - N₀) k`.
      let θ' : ℕ → ℝ := fun n => if n < N₀ then θ_inf k else θSeq (n - N₀) k
      have hθ'_conv : Filter.Tendsto θ' Filter.atTop (nhds (θ_inf k)) := by
        have hθk := Metric.tendsto_atTop.1 (hθ_inf k)
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := hθk ε hε
        refine ⟨N₀ + M, fun n hn => ?_⟩
        have hnotlt : ¬ (n < N₀) := by omega
        simp only [θ', if_neg hnotlt]
        exact hM (n - N₀) (by omega)
      have hr' := tendsto_rPart_of_tendsto (R₀ := R₀) (ω := ω) (φ := φ) ha_nonneg ha_sum hθ'_conv
      have hcomp := hr'.comp (Filter.tendsto_add_atTop_nat N₀)
      have heq : (fun m => rPart R₀ a ω φ (m + N₀) (θ' (m + N₀))) =
          (fun m => rPart R₀ a ω φ (N₀ + m) (θSeq m k)) := by
        ext m
        have hnotlt : ¬ (N₀ + m < N₀) := by omega
        have hsub : N₀ + m - N₀ = m := by omega
        rw [Nat.add_comm m N₀]
        simp only [θ', ite_eq_right hnotlt, hsub]
      rwa [← heq]
    have her_conv : Filter.Tendsto (fun m => e_r (θSeq m k)) Filter.atTop (nhds (e_r (θ_inf k))) :=
      ((Real.continuous_cos.prodMk Real.continuous_sin).tendsto (θ_inf k)).comp (hθ_inf k)
    have hpt_conv : Filter.Tendsto (fun m => rPart R₀ a ω φ (N₀ + m) (θSeq m k) • e_r (θSeq m k))
        Filter.atTop (nhds (rLim R₀ a ω φ (θ_inf k) • e_r (θ_inf k))) :=
      hr_conv.smul her_conv
    have hΦ_cont : Continuous Φ :=
      continuous_iff_continuousAt.2 (fun p => (hΦ p).continuousAt)
    exact (hΦ_cont.tendsto _).comp hpt_conv
  have hP_conv : Filter.Tendsto PSeq Filter.atTop (nhds Q_inf) :=
    tendsto_pi_nhds.2 hP_conv_k
  -- `F Q_inf = 0` by continuity of `F`.
  have hFQ_inf : F Q_inf = 0 := by
    have hF_conv : Filter.Tendsto (fun m => F (PSeq m)) Filter.atTop (nhds (F Q_inf)) :=
      (F.continuous.tendsto Q_inf).comp hP_conv
    have hF_zero : (fun m => F (PSeq m)) = (fun _ => (0 : Vec4)) := by
      ext m i
      exact congrFun (seq m).1.hSq i
    rw [hF_zero] at hF_conv
    exact tendsto_nhds_unique hF_conv tendsto_const_nhds
  -- Non-degeneracy: `‖Q_inf k - PSeq 0 k‖ ≤ ∑' m, ΔSeq m < s₀ / 4`, hence `‖Q_inf 1 - Q_inf 0‖ ≥ s₀ / 2`.
  have hP_drift : ∀ k : Fin 4, ‖Q_inf k - PSeq 0 k‖ ≤ ∑' m : ℕ, ΔSeq m := by
    intro k
    have hfin : ∀ M : ℕ, ‖PSeq M k - PSeq 0 k‖ ≤ ∑ m ∈ Finset.range M, ΔSeq m := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ]
        calc ‖PSeq (M + 1) k - PSeq 0 k‖
            = ‖(PSeq (M + 1) k - PSeq M k) + (PSeq M k - PSeq 0 k)‖ := by abel_nf
          _ ≤ ‖PSeq (M + 1) k - PSeq M k‖ + ‖PSeq M k - PSeq 0 k‖ := norm_add_le _ _
          _ ≤ ΔSeq M + ∑ m ∈ Finset.range M, ΔSeq m := add_le_add (hP_step M k) ih
          _ = (∑ m ∈ Finset.range M, ΔSeq m) + ΔSeq M := add_comm _ _
    have hle_tsum : ∀ M : ℕ, ‖PSeq M k - PSeq 0 k‖ ≤ ∑' m : ℕ, ΔSeq m := fun M =>
      (hfin M).trans (h_sum_Δ.1.sum_le_tsum (Finset.range M) (fun m _ => hΔ_nonneg m))
    have hnorm_conv : Filter.Tendsto (fun M => ‖PSeq M k - PSeq 0 k‖) Filter.atTop
        (nhds ‖Q_inf k - PSeq 0 k‖) :=
      ((hP_conv_k k).sub tendsto_const_nhds).norm
    exact le_of_tendsto hnorm_conv (Filter.Eventually.of_forall hle_tsum)
  have hside : s₀ / 2 ≤ ‖Q_inf 1 - Q_inf 0‖ := by
    have hP0_side : ‖PSeq 0 1 - PSeq 0 0‖ = s₀ := hs₀_def.symm
    have htri : ‖PSeq 0 1 - PSeq 0 0‖ ≤
        ‖Q_inf 1 - Q_inf 0‖ + ‖Q_inf 1 - PSeq 0 1‖ + ‖Q_inf 0 - PSeq 0 0‖ := by
      have hid : PSeq 0 1 - PSeq 0 0 =
          (Q_inf 1 - Q_inf 0) - (Q_inf 1 - PSeq 0 1) + (Q_inf 0 - PSeq 0 0) := by abel
      rw [hid]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hd0 := hP_drift 0
    have hd1 := hP_drift 1
    have hsum_lt := h_sum_Δ.2
    linarith
  exact ⟨θ_inf, hFQ_inf, hside⟩

/-! ## Explicit Super-Weierstrass Parameter Verification (Example 3.2) -/

/-- Super-Weierstrass amplitudes `a_n = 3^{-n}` and frequencies `ω_n = 2^{n^2}`. -/
noncomputable def superWeierA (n : ℕ) : ℝ := (3 : ℝ)⁻¹ ^ n
def superWeierW (n : ℕ) : ℕ := 2 ^ (n ^ 2)

theorem superWeier_tsum_a :
    Summable (fun n : ℕ => superWeierA (n + 1)) ∧
    ∑' n : ℕ, superWeierA (n + 1) = 1 / 2 := by
  have hgeom : Summable (fun n : ℕ => ((3 : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have heq : (fun n : ℕ => superWeierA (n + 1)) = (fun n : ℕ => (3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ n) := by
    ext n; simp [superWeierA, pow_succ']
  rw [heq]
  refine ⟨hgeom.mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem superWeier_summable_inv_w :
    Summable (fun n : ℕ => ((superWeierW (n + 1) : ℝ))⁻¹) := by
  have hgeom : Summable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hle : n ≤ (n + 1) ^ 2 := by nlinarith
  have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((n + 1) ^ 2) :=
    pow_le_pow_right₀ (by norm_num) hle
  rw [inv_pow]
  simpa [superWeierW] using inv_anti₀ (by positivity) hpow

/-- Fast lacunarity for `a_n = 3^{-n}`, `ω_n = 2^{n^2}`:
`M_N / (a_{N+1} ω_{N+1}) → 0` and `a_{N+1} ω_{N+1} → +∞` as `N → ∞`. -/
theorem superWeier_fast_lacunary :
    Filter.Tendsto
      (fun N : ℕ => MBound superWeierA superWeierW N /
        (superWeierA (N + 1) * (superWeierW (N + 1) : ℝ)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun N : ℕ => superWeierA (N + 1) * (superWeierW (N + 1) : ℝ))
      Filter.atTop Filter.atTop := by
  -- Helper: `(N : ℝ) * (3 / 4) ^ N → 0` via elementary geometric majorant `N ≤ 7 * (8/7)^N` -> `(6/7)^N`.
  have hN_pow_zero : Filter.Tendsto (fun N : ℕ => (3 / 2 : ℝ) * (N : ℝ) * (3 / 4 : ℝ) ^ N)
      Filter.atTop (nhds 0) := by
    have hgeom : Filter.Tendsto (fun N : ℕ => (21 / 2 : ℝ) * (6 / 7 : ℝ) ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (6 / 7 : ℝ) < 1)).const_mul (21 / 2 : ℝ)
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) hgeom
    have hN_le : (N : ℝ) ≤ 7 * (8 / 7 : ℝ) ^ N := by
      -- Bernoulli's inequality: `(1 + 1/7)^N ≥ 1 + N / 7`.
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 7 by norm_num) N
      have h17 : (1 : ℝ) + 1 / 7 = 8 / 7 := by norm_num
      rw [h17] at hb
      linarith
    have hmul : (3 / 4 : ℝ) ^ N * (8 / 7 : ℝ) ^ N = (6 / 7 : ℝ) ^ N := by
      rw [← mul_pow]; norm_num
    calc (3 / 2 : ℝ) * (N : ℝ) * (3 / 4 : ℝ) ^ N
        ≤ (3 / 2 : ℝ) * (7 * (8 / 7 : ℝ) ^ N) * (3 / 4 : ℝ) ^ N := by
          gcongr
      _ = (21 / 2 : ℝ) * ((3 / 4 : ℝ) ^ N * (8 / 7 : ℝ) ^ N) := by ring
      _ = (21 / 2 : ℝ) * (6 / 7 : ℝ) ^ N := by rw [hmul]
  have hdenom_eq : ∀ N : ℕ, superWeierA (N + 1) * (superWeierW (N + 1) : ℝ) =
      (2 / 3 : ℝ) * (4 / 3 : ℝ) ^ N * (2 : ℝ) ^ (N ^ 2) := by
    intro N
    simp only [superWeierA, superWeierW, Nat.cast_pow, Nat.cast_ofNat]
    have hexp : (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 := by ring
    rw [pow_succ, hexp, pow_add, pow_add, pow_one, pow_mul, inv_pow, div_pow]
    norm_num
    ring
  constructor
  · refine squeeze_zero (fun N => ?_) (fun N => ?_) hN_pow_zero
    · have hM : 0 ≤ MBound superWeierA superWeierW N :=
        Finset.sum_nonneg (fun n _ => by dsimp [superWeierA, superWeierW]; positivity)
      have hd : 0 < superWeierA (N + 1) * (superWeierW (N + 1) : ℝ) := by
        dsimp [superWeierA, superWeierW]; positivity
      exact div_nonneg hM (le_of_lt hd)
    · have hM_le : MBound superWeierA superWeierW N ≤ (N : ℝ) * (2 : ℝ) ^ (N ^ 2) := by
        unfold MBound
        calc ∑ n ∈ Finset.Icc 1 N, superWeierA n * (superWeierW n : ℝ)
            ≤ ∑ _n ∈ Finset.Icc 1 N, (2 : ℝ) ^ (N ^ 2) := by
              refine Finset.sum_le_sum (fun n hn => ?_)
              have hnN : n ≤ N := (Finset.mem_Icc.1 hn).2
              have ha1 : superWeierA n ≤ 1 := by
                dsimp [superWeierA]
                exact pow_le_one₀ (by norm_num) (by norm_num)
              have hw : (superWeierW n : ℝ) ≤ (2 : ℝ) ^ (N ^ 2) := by
                simp only [superWeierW, Nat.cast_pow, Nat.cast_ofNat]
                exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hnN 2)
              calc superWeierA n * (superWeierW n : ℝ)
                  ≤ 1 * (2 : ℝ) ^ (N ^ 2) := mul_le_mul ha1 hw (by positivity) (by norm_num)
                _ = (2 : ℝ) ^ (N ^ 2) := one_mul _
          _ = (N : ℝ) * (2 : ℝ) ^ (N ^ 2) := by
              simp [Finset.sum_const, Nat.card_Icc]
      rw [hdenom_eq N]
      have hpos : 0 < (2 / 3 : ℝ) * (4 / 3 : ℝ) ^ N * (2 : ℝ) ^ (N ^ 2) := by positivity
      calc MBound superWeierA superWeierW N / ((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ N * (2 : ℝ) ^ (N ^ 2))
          ≤ ((N : ℝ) * (2 : ℝ) ^ (N ^ 2)) / ((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ N * (2 : ℝ) ^ (N ^ 2)) :=
            div_le_div_of_nonneg_right hM_le (le_of_lt hpos)
        _ = (3 / 2 : ℝ) * (N : ℝ) * (3 / 4 : ℝ) ^ N := by
            have h2ne : (2 : ℝ) ^ (N ^ 2) ≠ 0 := by positivity
            have h43 : ((4 / 3 : ℝ) ^ N)⁻¹ = (3 / 4 : ℝ) ^ N := by
              rw [← inv_pow, inv_div]
            field_simp [h2ne]
            rw [← h43]
            field_simp [show (4 / 3 : ℝ) ^ N ≠ 0 by positivity]
  · -- `a_{N+1} ω_{N+1} ≥ (2/3) * (4/3)^N → +∞`.
    have hgrow : Filter.Tendsto (fun N : ℕ => (2 / 3 : ℝ) * (4 / 3 : ℝ) ^ N) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3))
    refine Filter.tendsto_atTop_mono (fun N => ?_) hgrow
    rw [hdenom_eq N]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (N ^ 2) := one_le_pow₀ (by norm_num)
    calc (2 / 3 : ℝ) * (4 / 3 : ℝ) ^ N
        = (2 / 3 : ℝ) * (4 / 3 : ℝ) ^ N * 1 := (mul_one _).symm
      _ ≤ (2 / 3 : ℝ) * (4 / 3 : ℝ) ^ N * (2 : ℝ) ^ (N ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

/-! ## Unconditional Boss #1 Corollary (Corollary 3.3, starting at `N₀ = 0`) -/

/-- Global area-preserving `C^∞` quartic-shear diffeomorphism for unconditional Boss #1:
`u = x + 4(y⁴ - y²)`, `v = y + (u⁴ - u²)`.
Composition of two polynomial shears (`det J ≡ 1`), fixing all four vertices
`(1, 0), (0, 1), (-1, 0), (0, -1)` of the unit square while breaking radial symmetry (`det L₀ = -64`). -/
def boss1Phi (p : Pt) : Pt :=
  let u := p.1 + 4 * (p.2 ^ 4 - p.2 ^ 2)
  (u, p.2 + (u ^ 4 - u ^ 2))

/-- Explicit global polynomial inverse of `boss1Phi`. -/
def boss1PhiInv (q : Pt) : Pt :=
  let y := q.2 - (q.1 ^ 4 - q.1 ^ 2)
  (q.1 - 4 * (y ^ 4 - y ^ 2), y)

lemma boss1Phi_left_inv (p : Pt) : boss1PhiInv (boss1Phi p) = p := by
  apply Prod.ext <;> dsimp [boss1Phi, boss1PhiInv] <;> ring

lemma boss1Phi_right_inv (q : Pt) : boss1Phi (boss1PhiInv q) = q := by
  apply Prod.ext <;> dsimp [boss1Phi, boss1PhiInv] <;> ring

/-- Exact Fréchet derivative `d(boss1Phi)_p` as a continuous linear map `ℝ² →L[ℝ] ℝ²`. -/
noncomputable def boss1DPhi (p : Pt) : Pt →L[ℝ] Pt :=
  let u := p.1 + 4 * (p.2 ^ 4 - p.2 ^ 2)
  let du : Pt →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ + (16 * p.2 ^ 3 - 8 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let dv : Pt →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ℝ ℝ + (4 * u ^ 3 - 2 * u) • du
  du.prod dv

lemma hasFDerivAt_boss1Phi (p : Pt) : HasFDerivAt boss1Phi (boss1DPhi p) p := by
  have h1 : HasFDerivAt (fun x : Pt => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Pt => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  set u : ℝ := p.1 + 4 * (p.2 ^ 4 - p.2 ^ 2)
  set du : Pt →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ + (16 * p.2 ^ 3 - 8 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hu : HasFDerivAt (fun x : Pt => x.1 + 4 * (x.2 ^ 4 - x.2 ^ 2)) du p := by
    have h4 := h2.pow 4
    have h2p := h2.pow 2
    have hsub := (h4.sub h2p).const_mul (4 : ℝ)
    have hadd := h1.add hsub
    have hclm : ContinuousLinearMap.fst ℝ ℝ ℝ +
        (4 : ℝ) • (((4 : ℕ) • p.2 ^ (4 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ -
                   ((2 : ℕ) • p.2 ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) = du := by
      apply ContinuousLinearMap.ext; intro v
      simp [du]; ring
    rw [hclm] at hadd
    exact hadd
  set dv : Pt →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ℝ ℝ + (4 * u ^ 3 - 2 * u) • du
  have hv : HasFDerivAt
      (fun x : Pt => x.2 + ((x.1 + 4 * (x.2 ^ 4 - x.2 ^ 2)) ^ 4 -
        (x.1 + 4 * (x.2 ^ 4 - x.2 ^ 2)) ^ 2)) dv p := by
    have h4 := hu.pow 4
    have h2p := hu.pow 2
    have hadd := h2.add (h4.sub h2p)
    have hclm : ContinuousLinearMap.snd ℝ ℝ ℝ +
        (((4 : ℕ) • (p.1 + 4 * (p.2 ^ 4 - p.2 ^ 2)) ^ (4 - 1)) • du -
         ((2 : ℕ) • (p.1 + 4 * (p.2 ^ 4 - p.2 ^ 2)) ^ (2 - 1)) • du) = dv := by
      apply ContinuousLinearMap.ext; intro v
      simp [dv, u]; ring
    rw [hclm] at hadd
    exact hadd
  exact hu.prodMk hv

/-- Explicit `C¹`, `C²`, and polar Lipschitz bounds for `boss1DPhi` on `disk (5 / 4)`. -/
lemma boss1DPhi_bounds_on_disk :
    (∀ p ∈ disk (5 / 4), ‖boss1DPhi p‖ ≤ (10 ^ 5 : ℝ)) ∧
    (∀ p ∈ disk (5 / 4), ∀ q ∈ disk (5 / 4),
      ‖boss1DPhi p - boss1DPhi q‖ ≤ (2 * 10 ^ 6 : ℝ) * ‖p - q‖) ∧
    (∀ r₁ ∈ Set.Icc (0 : ℝ) (5 / 4), ∀ r₂ ∈ Set.Icc (0 : ℝ) (5 / 4), ∀ θ₁ θ₂ : ℝ,
      ‖boss1DPhi (r₁ • e_r θ₁) (e_r θ₁) - boss1DPhi (r₂ • e_r θ₂) (e_r θ₂)‖ ≤
        (3 * 10 ^ 6 : ℝ) * (|r₁ - r₂| + |θ₁ - θ₂|)) := by
  have hcoord : ∀ p ∈ disk (5 / 4), |p.1| ≤ 5 / 4 ∧ |p.2| ≤ 5 / 4 := by
    intro p hp
    have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := hp
    constructor
    · have h1 : |p.1| ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg p.2]
      rcases le_or_gt |p.1| (5 / 4 : ℝ) with hle | hgt
      · exact hle
      · exfalso; nlinarith [abs_nonneg p.1]
    · have h2 : |p.2| ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg p.1]
      rcases le_or_gt |p.2| (5 / 4 : ℝ) with hle | hgt
      · exact hle
      · exfalso; nlinarith [abs_nonneg p.2]
  have hu_le : ∀ p ∈ disk (5 / 4), |p.1 + 4 * (p.2 ^ 4 - p.2 ^ 2)| ≤ 8 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hcoord p hp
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
    calc |p.1 + 4 * (p.2 ^ 4 - p.2 ^ 2)|
        ≤ |p.1| + |4 * (p.2 ^ 4 - p.2 ^ 2)| := abs_add_le _ _
      _ = |p.1| + 4 * |p.2 ^ 4 - p.2 ^ 2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ 5 / 4 + 4 * (25 / 16) := by linarith
      _ ≤ 8 := by norm_num
  have hfp_le : ∀ y : ℝ, |y| ≤ 5 / 4 → |16 * y ^ 3 - 8 * y| ≤ 42 := by
    intro y hy
    have hy3 : |y| ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg y) hy 3
    calc |16 * y ^ 3 - 8 * y|
        ≤ |16 * y ^ 3| + |8 * y| := abs_sub _ _
      _ = 16 * |y| ^ 3 + 8 * |y| := by
            rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 16),
                abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      _ ≤ 16 * (5 / 4 : ℝ) ^ 3 + 8 * (5 / 4 : ℝ) := by linarith
      _ ≤ 42 := by norm_num
  have hgp_le : ∀ u : ℝ, |u| ≤ 8 → |4 * u ^ 3 - 2 * u| ≤ 2064 := by
    intro u hu
    have hu3 : |u| ^ 3 ≤ (8 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu 3
    calc |4 * u ^ 3 - 2 * u|
        ≤ |4 * u ^ 3| + |2 * u| := abs_sub _ _
      _ = 4 * |u| ^ 3 + 2 * |u| := by
            rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 4 * (8 : ℝ) ^ 3 + 2 * 8 := by linarith
      _ = 2064 := by norm_num
  have hcube_sub : ∀ {a b B : ℝ}, 0 ≤ B → |a| ≤ B → |b| ≤ B →
      |a ^ 3 - b ^ 3| ≤ 3 * B ^ 2 * |a - b| := by
    intro a b B hB ha hb
    rw [show a ^ 3 - b ^ 3 = (a ^ 2 + a * b + b ^ 2) * (a - b) by ring, abs_mul]
    have hfac : |a ^ 2 + a * b + b ^ 2| ≤ 3 * B ^ 2 := by
      have ha2 : |a| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg a) ha 2
      have hb2 : |b| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg b) hb 2
      have hab : |a| * |b| ≤ B ^ 2 := by
        calc |a| * |b| ≤ B * B := mul_le_mul ha hb (abs_nonneg b) hB
          _ = B ^ 2 := (sq B).symm
      calc |a ^ 2 + a * b + b ^ 2|
          ≤ |a ^ 2 + a * b| + |b ^ 2| := abs_add_le _ _
        _ ≤ (|a ^ 2| + |a * b|) + |b ^ 2| := add_le_add (abs_add_le _ _) le_rfl
        _ = |a| ^ 2 + |a| * |b| + |b| ^ 2 := by rw [abs_pow, abs_pow, abs_mul]
        _ ≤ 3 * B ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  have hpow4_sub : ∀ {a b B : ℝ}, 0 ≤ B → |a| ≤ B → |b| ≤ B →
      |a ^ 4 - b ^ 4| ≤ 4 * B ^ 3 * |a - b| := by
    intro a b B hB ha hb
    rw [show a ^ 4 - b ^ 4 = (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) * (a - b) by ring, abs_mul]
    have hfac : |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3| ≤ 4 * B ^ 3 := by
      have ha3 : |a| ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (abs_nonneg a) ha 3
      have hb3 : |b| ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (abs_nonneg b) hb 3
      have ha2b : |a| ^ 2 * |b| ≤ B ^ 3 := by
        calc |a| ^ 2 * |b| ≤ B ^ 2 * B :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg a) ha 2) hb (abs_nonneg b) (sq_nonneg B)
          _ = B ^ 3 := by ring
      have hab2 : |a| * |b| ^ 2 ≤ B ^ 3 := by
        calc |a| * |b| ^ 2 ≤ B * B ^ 2 :=
              mul_le_mul ha (pow_le_pow_left₀ (abs_nonneg b) hb 2) (sq_nonneg _) hB
          _ = B ^ 3 := by ring
      calc |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3|
          ≤ |a ^ 3 + a ^ 2 * b + a * b ^ 2| + |b ^ 3| := abs_add_le _ _
        _ ≤ (|a ^ 3 + a ^ 2 * b| + |a * b ^ 2|) + |b ^ 3| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ ((|a ^ 3| + |a ^ 2 * b|) + |a * b ^ 2|) + |b ^ 3| :=
            add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ = |a| ^ 3 + |a| ^ 2 * |b| + |a| * |b| ^ 2 + |b| ^ 3 := by
            simp only [abs_mul, abs_pow]
        _ ≤ 4 * B ^ 3 := by linarith
    exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  have hK1 : ∀ p ∈ disk (5 / 4), ‖boss1DPhi p‖ ≤ (10 ^ 5 : ℝ) := by
    intro p hp
    obtain ⟨_, hp2⟩ := hcoord p hp
    have hu := hu_le p hp
    have hfp := hfp_le p.2 hp2
    have hgp := hgp_le (p.1 + 4 * (p.2 ^ 4 - p.2 ^ 2)) hu
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    have hv1 : |v.1| ≤ ‖v‖ := abs_fst_le_norm v
    have hv2 : |v.2| ≤ ‖v‖ := abs_snd_le_norm v
    set u := p.1 + 4 * (p.2 ^ 4 - p.2 ^ 2)
    set f' := 16 * p.2 ^ 3 - 8 * p.2
    set g' := 4 * u ^ 3 - 2 * u
    set duv := v.1 + f' * v.2
    have hduv : |duv| ≤ 43 * ‖v‖ := by
      calc |v.1 + f' * v.2| ≤ |v.1| + |f' * v.2| := abs_add_le _ _
        _ = |v.1| + |f'| * |v.2| := by rw [abs_mul]
        _ ≤ ‖v‖ + 42 * ‖v‖ := add_le_add hv1 (mul_le_mul hfp hv2 (abs_nonneg _) (by norm_num))
        _ = 43 * ‖v‖ := by ring
    have hfst : |duv| ≤ (10 ^ 5 : ℝ) * ‖v‖ := by nlinarith [norm_nonneg v]
    have hsnd : |v.2 + g' * duv| ≤ (10 ^ 5 : ℝ) * ‖v‖ := by
      calc |v.2 + g' * duv| ≤ |v.2| + |g' * duv| := abs_add_le _ _
        _ = |v.2| + |g'| * |duv| := by rw [abs_mul]
        _ ≤ ‖v‖ + 2064 * (43 * ‖v‖) :=
            add_le_add hv2 (mul_le_mul hgp hduv (abs_nonneg _) (by norm_num))
        _ ≤ (10 ^ 5 : ℝ) * ‖v‖ := by nlinarith [norm_nonneg v]
    rw [norm_pt_eq]
    exact max_le hfst hsnd
  have hK2 : ∀ p ∈ disk (5 / 4), ∀ q ∈ disk (5 / 4),
      ‖boss1DPhi p - boss1DPhi q‖ ≤ (2 * 10 ^ 6 : ℝ) * ‖p - q‖ := by
    intro p hp q hq
    obtain ⟨_, hp2⟩ := hcoord p hp
    obtain ⟨_, hq2⟩ := hcoord q hq
    have hup := hu_le p hp
    have huq := hu_le q hq
    have hfpp := hfp_le p.2 hp2
    have hgpq := hgp_le (q.1 + 4 * (q.2 ^ 4 - q.2 ^ 2)) huq
    have hd1 : |p.1 - q.1| ≤ ‖p - q‖ := abs_fst_le_norm (p - q)
    have hd2 : |p.2 - q.2| ≤ ‖p - q‖ := abs_snd_le_norm (p - q)
    set up := p.1 + 4 * (p.2 ^ 4 - p.2 ^ 2)
    set uq := q.1 + 4 * (q.2 ^ 4 - q.2 ^ 2)
    set fp := 16 * p.2 ^ 3 - 8 * p.2
    set fq := 16 * q.2 ^ 3 - 8 * q.2
    set gp := 4 * up ^ 3 - 2 * up
    set gq := 4 * uq ^ 3 - 2 * uq
    have hfp_diff : |fp - fq| ≤ 83 * ‖p - q‖ := by
      have hc := hcube_sub (by norm_num : (0 : ℝ) ≤ 5 / 4) hp2 hq2
      calc |fp - fq| = |16 * (p.2 ^ 3 - q.2 ^ 3) - 8 * (p.2 - q.2)| := by congr 1; dsimp only [fp, fq]; ring
        _ ≤ |16 * (p.2 ^ 3 - q.2 ^ 3)| + |8 * (p.2 - q.2)| := abs_sub _ _
        _ = 16 * |p.2 ^ 3 - q.2 ^ 3| + 8 * |p.2 - q.2| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16),
                  abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        _ ≤ 16 * (3 * (5 / 4 : ℝ) ^ 2 * |p.2 - q.2|) + 8 * |p.2 - q.2| := by linarith
        _ = 83 * |p.2 - q.2| := by ring
        _ ≤ 83 * ‖p - q‖ := by linarith
    have hu_diff : |up - uq| ≤ 43 * ‖p - q‖ := by
      have h4 := hpow4_sub (by norm_num : (0 : ℝ) ≤ 5 / 4) hp2 hq2
      have h2 : |p.2 ^ 2 - q.2 ^ 2| ≤ (5 / 2 : ℝ) * |p.2 - q.2| := by
        rw [show p.2 ^ 2 - q.2 ^ 2 = (p.2 + q.2) * (p.2 - q.2) by ring, abs_mul]
        have hsum : |p.2 + q.2| ≤ 5 / 2 := (abs_add_le _ _).trans (by linarith)
        exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      calc |up - uq| = |(p.1 - q.1) + 4 * ((p.2 ^ 4 - q.2 ^ 4) - (p.2 ^ 2 - q.2 ^ 2))| := by
              congr 1; dsimp only [up, uq]; ring
        _ ≤ |p.1 - q.1| + |4 * ((p.2 ^ 4 - q.2 ^ 4) - (p.2 ^ 2 - q.2 ^ 2))| := abs_add_le _ _
        _ = |p.1 - q.1| + 4 * |(p.2 ^ 4 - q.2 ^ 4) - (p.2 ^ 2 - q.2 ^ 2)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ |p.1 - q.1| + 4 * (|p.2 ^ 4 - q.2 ^ 4| + |p.2 ^ 2 - q.2 ^ 2|) := by
              linarith [abs_sub (p.2 ^ 4 - q.2 ^ 4) (p.2 ^ 2 - q.2 ^ 2)]
        _ ≤ |p.1 - q.1| + 4 * (4 * (5 / 4 : ℝ) ^ 3 * |p.2 - q.2| + (5 / 2 : ℝ) * |p.2 - q.2|) := by
              linarith
        _ ≤ ‖p - q‖ + 42 * ‖p - q‖ := by nlinarith [abs_nonneg (p.2 - q.2)]
        _ = 43 * ‖p - q‖ := by ring
    have hgp_diff : |gp - gq| ≤ 33110 * ‖p - q‖ := by
      have hc := hcube_sub (by norm_num : (0 : ℝ) ≤ 8) hup huq
      calc |gp - gq| = |4 * (up ^ 3 - uq ^ 3) - 2 * (up - uq)| := by congr 1; dsimp only [gp, gq]; ring
        _ ≤ |4 * (up ^ 3 - uq ^ 3)| + |2 * (up - uq)| := abs_sub _ _
        _ = 4 * |up ^ 3 - uq ^ 3| + 2 * |up - uq| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                  abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 4 * (3 * (8 : ℝ) ^ 2 * |up - uq|) + 2 * |up - uq| := by linarith
        _ = 770 * |up - uq| := by ring
        _ ≤ 770 * (43 * ‖p - q‖) := by linarith
        _ = 33110 * ‖p - q‖ := by ring
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    have hv1 : |v.1| ≤ ‖v‖ := abs_fst_le_norm v
    have hv2 : |v.2| ≤ ‖v‖ := abs_snd_le_norm v
    have hduvp : |v.1 + fp * v.2| ≤ 43 * ‖v‖ := by
      calc |v.1 + fp * v.2| ≤ |v.1| + |fp| * |v.2| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ ‖v‖ + 42 * ‖v‖ := add_le_add hv1 (mul_le_mul hfpp hv2 (abs_nonneg _) (by norm_num))
        _ = 43 * ‖v‖ := by ring
    have hfst : |(v.1 + fp * v.2) - (v.1 + fq * v.2)| ≤ (2 * 10 ^ 6 : ℝ) * ‖p - q‖ * ‖v‖ := by
      rw [show (v.1 + fp * v.2) - (v.1 + fq * v.2) = (fp - fq) * v.2 by ring, abs_mul]
      calc |fp - fq| * |v.2| ≤ (83 * ‖p - q‖) * ‖v‖ :=
            mul_le_mul hfp_diff hv2 (abs_nonneg _) (by positivity)
        _ ≤ (2 * 10 ^ 6 : ℝ) * ‖p - q‖ * ‖v‖ := by nlinarith [norm_nonneg (p - q), norm_nonneg v]
    have hsnd : |(v.2 + gp * (v.1 + fp * v.2)) - (v.2 + gq * (v.1 + fq * v.2))| ≤
        (2 * 10 ^ 6 : ℝ) * ‖p - q‖ * ‖v‖ := by
      have hsplit : (v.2 + gp * (v.1 + fp * v.2)) - (v.2 + gq * (v.1 + fq * v.2)) =
          (gp - gq) * (v.1 + fp * v.2) + gq * ((fp - fq) * v.2) := by ring
      rw [hsplit]
      have ht1 : |(gp - gq) * (v.1 + fp * v.2)| ≤ 1423730 * ‖p - q‖ * ‖v‖ := by
        rw [abs_mul]
        calc |gp - gq| * |v.1 + fp * v.2| ≤ (33110 * ‖p - q‖) * (43 * ‖v‖) :=
              mul_le_mul hgp_diff hduvp (abs_nonneg _) (by positivity)
          _ = 1423730 * ‖p - q‖ * ‖v‖ := by ring
      have ht2 : |gq * ((fp - fq) * v.2)| ≤ 171312 * ‖p - q‖ * ‖v‖ := by
        rw [abs_mul, abs_mul]
        have hinner : |fp - fq| * |v.2| ≤ (83 * ‖p - q‖) * ‖v‖ :=
          mul_le_mul hfp_diff hv2 (abs_nonneg _) (by positivity)
        calc |gq| * (|fp - fq| * |v.2|) ≤ 2064 * ((83 * ‖p - q‖) * ‖v‖) :=
              mul_le_mul hgpq hinner (by positivity) (by norm_num)
          _ = 171312 * ‖p - q‖ * ‖v‖ := by ring
      calc |(gp - gq) * (v.1 + fp * v.2) + gq * ((fp - fq) * v.2)|
          ≤ |(gp - gq) * (v.1 + fp * v.2)| + |gq * ((fp - fq) * v.2)| := abs_add_le _ _
        _ ≤ (2 * 10 ^ 6 : ℝ) * ‖p - q‖ * ‖v‖ := by nlinarith [norm_nonneg (p - q), norm_nonneg v]
    rw [sub_apply, norm_pt_eq]
    exact max_le hfst hsnd
  refine ⟨hK1, hK2, fun r₁ hr₁ r₂ hr₂ θ₁ θ₂ => ?_⟩
  set p₁ := r₁ • e_r θ₁
  set p₂ := r₂ • e_r θ₂
  have hp₁ : p₁ ∈ disk (5 / 4) := mem_disk_polar hr₁.1 hr₁.2 θ₁
  have hp₂ : p₂ ∈ disk (5 / 4) := mem_disk_polar hr₂.1 hr₂.2 θ₂
  have hsplit : boss1DPhi p₁ (e_r θ₁) - boss1DPhi p₂ (e_r θ₂) =
      (boss1DPhi p₁ - boss1DPhi p₂) (e_r θ₁) + boss1DPhi p₂ (e_r θ₁ - e_r θ₂) := by
    simp only [sub_apply, map_sub]; abel
  rw [hsplit]
  have hp_diff : ‖p₁ - p₂‖ ≤ (5 / 4 : ℝ) * (|r₁ - r₂| + |θ₁ - θ₂|) := by
    have hps : p₁ - p₂ = (r₁ - r₂) • e_r θ₁ + r₂ • (e_r θ₁ - e_r θ₂) := by
      simp only [p₁, p₂, sub_smul, smul_sub]; abel
    rw [hps]
    have ha : ‖(r₁ - r₂) • e_r θ₁‖ ≤ |r₁ - r₂| := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |r₁ - r₂| * ‖e_r θ₁‖ ≤ |r₁ - r₂| * 1 :=
            mul_le_mul_of_nonneg_left (norm_e_r_le _) (abs_nonneg _)
        _ = |r₁ - r₂| := mul_one _
    have hb : ‖r₂ • (e_r θ₁ - e_r θ₂)‖ ≤ (5 / 4 : ℝ) * |θ₁ - θ₂| := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₂.1]
      exact mul_le_mul hr₂.2 (norm_e_r_sub_le θ₁ θ₂) (norm_nonneg _) (by norm_num)
    have htri := norm_add_le ((r₁ - r₂) • e_r θ₁) (r₂ • (e_r θ₁ - e_r θ₂))
    linarith [abs_nonneg (r₁ - r₂)]
  have ht1 : ‖(boss1DPhi p₁ - boss1DPhi p₂) (e_r θ₁)‖ ≤
      (2 * 10 ^ 6 : ℝ) * ((5 / 4 : ℝ) * (|r₁ - r₂| + |θ₁ - θ₂|)) := by
    calc ‖(boss1DPhi p₁ - boss1DPhi p₂) (e_r θ₁)‖
        ≤ ‖boss1DPhi p₁ - boss1DPhi p₂‖ * ‖e_r θ₁‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((2 * 10 ^ 6 : ℝ) * ‖p₁ - p₂‖) * 1 :=
          mul_le_mul (hK2 p₁ hp₁ p₂ hp₂) (norm_e_r_le _) (norm_nonneg _) (by positivity)
      _ = (2 * 10 ^ 6 : ℝ) * ‖p₁ - p₂‖ := mul_one _
      _ ≤ (2 * 10 ^ 6 : ℝ) * ((5 / 4 : ℝ) * (|r₁ - r₂| + |θ₁ - θ₂|)) :=
          mul_le_mul_of_nonneg_left hp_diff (by positivity)
  have ht2 : ‖boss1DPhi p₂ (e_r θ₁ - e_r θ₂)‖ ≤ (10 ^ 5 : ℝ) * |θ₁ - θ₂| := by
    calc ‖boss1DPhi p₂ (e_r θ₁ - e_r θ₂)‖
        ≤ ‖boss1DPhi p₂‖ * ‖e_r θ₁ - e_r θ₂‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (10 ^ 5 : ℝ) * |θ₁ - θ₂| :=
          mul_le_mul (hK1 p₂ hp₂) (norm_e_r_sub_le θ₁ θ₂) (norm_nonneg _) (by positivity)
  calc ‖(boss1DPhi p₁ - boss1DPhi p₂) (e_r θ₁) + boss1DPhi p₂ (e_r θ₁ - e_r θ₂)‖
      ≤ ‖(boss1DPhi p₁ - boss1DPhi p₂) (e_r θ₁)‖ + ‖boss1DPhi p₂ (e_r θ₁ - e_r θ₂)‖ :=
        norm_add_le _ _
    _ ≤ (3 * 10 ^ 6 : ℝ) * (|r₁ - r₂| + |θ₁ - θ₂|) := by
        linarith [abs_nonneg (r₁ - r₂), abs_nonneg (θ₁ - θ₂)]

/-- Base polar angles `θ₀ = (0, π/2, π, 3π/2)` for the exact unit square on `boss1Phi(S¹)`. -/
noncomputable def boss1Theta0 : Fin 4 → ℝ := ![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2]

lemma boss1_er_theta0 (k : Fin 4) :
    e_r (boss1Theta0 k) = (![(1, 0), (0, 1), (-1, 0), (0, -1)] : Quad) k := by
  fin_cases k
  · simp [boss1Theta0, e_r]
  · simp [boss1Theta0, e_r]
  · simp [boss1Theta0, e_r]
  · change (Real.cos (3 * Real.pi / 2), Real.sin (3 * Real.pi / 2)) = (0, -1)
    have h3 : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
    rw [h3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, neg_zero]

lemma boss1_u0 (k : Fin 4) :
    boss1DPhi (e_r (boss1Theta0 k)) (e_r (boss1Theta0 k)) =
      (![(1, 2), (8, 1), (-1, 2), (8, -1)] : Quad) k := by
  rw [boss1_er_theta0 k]
  fin_cases k <;> apply Prod.ext <;> simp [boss1DPhi] <;> norm_num

/-- **Exact initial Jacobian determinant (`det L₀ = -64`)** for `boss1Phi` on the unit square at `N₀ = 0`. -/
theorem boss1_det_L0 :
    (squareMatrix (fun k => boss1DPhi (e_r (boss1Theta0 k)) (e_r (boss1Theta0 k)))).det = -64 := by
  have hu : (fun k => boss1DPhi (e_r (boss1Theta0 k)) (e_r (boss1Theta0 k))) =
      ![(1, 2), (8, 1), (-1, 2), (8, -1)] := funext boss1_u0
  rw [hu, det_squareMatrix_formula]
  norm_num

/-- Shifted Super-Weierstrass amplitudes `a_n = 3^{-(n + 30)}`, frequencies `ω_n = 2^{(n + 30)²}`,
and symmetry-breaking phases `φ_n = n` for the unconditional Boss #1 curve at `N₀ = 0`. -/
noncomputable def boss1A (n : ℕ) : ℝ := (3 : ℝ)⁻¹ ^ (n + 30)
def boss1W (n : ℕ) : ℕ := 2 ^ ((n + 30) ^ 2)
def boss1Phase (n : ℕ) : ℝ := (n : ℝ)

set_option maxHeartbeats 400000 in
/-- **Corollary 3.3 (Unconditional Warped Super-Weierstrass Curve / Boss #1)**:
The explicit asymmetric zero-area Jordan curve
`γ(θ) = boss1Phi(r(θ) e_r(θ))` with `r(θ) = 1 + ∑_{n=1}^∞ 3^{-(n+30)} cos(2^{(n+30)²} θ + n)`
(of infinite `p`-variation for every `p > 0` and outside Matschke's `1 + √2` annulus bound)
unconditionally admits a non-degenerate inscribed square of `ℓ^∞`-side length at least `1 / 2`. -/
theorem corollary_boss1_super_weierstrass :
    ∃ θ_inf : Fin 4 → ℝ,
      let Q_inf : Quad := fun k =>
        boss1Phi (rLim 1 boss1A boss1W boss1Phase (θ_inf k) • e_r (θ_inf k))
      F Q_inf = 0 ∧ (1 / 2 : ℝ) ≤ ‖Q_inf 1 - Q_inf 0‖ := by
  -- Basic positivity & summability of `boss1A`.
  have ha_pos : ∀ n ≥ 1, 0 < boss1A n := fun n _ => by dsimp [boss1A]; positivity
  have hω_pos : ∀ n ≥ 1, 0 < boss1W n := fun n _ => by dsimp [boss1W]; positivity
  have ha_sum_val : Summable (fun n : ℕ => boss1A (n + 1)) ∧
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
  set r_min : ℝ := 1 - ∑' n : ℕ, boss1A (n + 1)
  set r_max : ℝ := 1 + ∑' n : ℕ, boss1A (n + 1)
  have hsum_small : ∑' n : ℕ, boss1A (n + 1) ≤ 1 / 4 := by
    rw [ha_sum_val.2]
    have h1 : ((3 : ℝ)⁻¹) ^ 30 ≤ 1 / 2 := by
      have : ((3 : ℝ)⁻¹) ^ 30 ≤ ((3 : ℝ)⁻¹) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    linarith
  have hr_min_pos : 0 < r_min := by dsimp [r_min]; linarith
  have hr_min_nonneg : 0 ≤ r_min := le_of_lt hr_min_pos
  have hr_max_pos : 0 < r_max := by
    have hnonneg : 0 ≤ ∑' n : ℕ, boss1A (n + 1) := by rw [ha_sum_val.2]; positivity
    dsimp [r_max]; linarith
  have hr_max_nonneg : 0 ≤ r_max := le_of_lt hr_max_pos
  have hr_max_le : r_max ≤ 5 / 4 := by dsimp [r_max]; linarith
  have hdisk_sub : ∀ p ∈ disk r_max, p ∈ disk (5 / 4) := by
    intro p hp
    change p.1 ^ 2 + p.2 ^ 2 ≤ (5 / 4 : ℝ) ^ 2
    exact le_trans hp (by nlinarith)
  obtain ⟨hK1_disk, hK2_disk, hKLip_disk⟩ := boss1DPhi_bounds_on_disk
  have hK1 : ∀ p ∈ disk r_max, ‖boss1DPhi p‖ ≤ (10 ^ 5 : ℝ) := fun p hp => hK1_disk p (hdisk_sub p hp)
  have hK2 : ∀ p ∈ disk r_max, ∀ q ∈ disk r_max,
      ‖boss1DPhi p - boss1DPhi q‖ ≤ (2 * 10 ^ 6 : ℝ) * ‖p - q‖ :=
    fun p hp q hq => hK2_disk p (hdisk_sub p hp) q (hdisk_sub q hq)
  have hKLip : ∀ r₁ ∈ Set.Icc r_min r_max, ∀ r₂ ∈ Set.Icc r_min r_max, ∀ θ₁ θ₂ : ℝ,
      ‖boss1DPhi (r₁ • e_r θ₁) (e_r θ₁) - boss1DPhi (r₂ • e_r θ₂) (e_r θ₂)‖ ≤
        (3 * 10 ^ 6 : ℝ) * (|r₁ - r₂| + |θ₁ - θ₂|) :=
    fun r₁ hr₁ r₂ hr₂ θ₁ θ₂ =>
      hKLip_disk r₁ ⟨hr_min_nonneg.trans hr₁.1, hr₁.2.trans hr_max_le⟩
                 r₂ ⟨hr_min_nonneg.trans hr₂.1, hr₂.2.trans hr_max_le⟩ θ₁ θ₂
  -- Base square at `N₀ = 0`: `rPart 1 boss1A boss1W boss1Phase 0 θ = 1`.
  have hrPart0 : ∀ θ : ℝ, rPart 1 boss1A boss1W boss1Phase 0 θ = 1 := by
    intro θ
    unfold rPart
    rw [Finset.Icc_eq_empty (by decide : ¬ (1 ≤ 0)), Finset.sum_empty, add_zero]
  have hPhi_v0 : ∀ k : Fin 4,
      boss1Phi (rPart 1 boss1A boss1W boss1Phase 0 (boss1Theta0 k) • e_r (boss1Theta0 k)) =
        (![(1, 0), (0, 1), (-1, 0), (0, -1)] : Quad) k := by
    intro k
    rw [hrPart0, one_smul, boss1_er_theta0 k]
    fin_cases k <;> apply Prod.ext <;> simp [boss1Phi] <;> norm_num
  have hQ₀ : F (fun k => boss1Phi (rPart 1 boss1A boss1W boss1Phase 0 (boss1Theta0 k) • e_r (boss1Theta0 k))) = 0 := by
    have heq : (fun k => boss1Phi (rPart 1 boss1A boss1W boss1Phase 0 (boss1Theta0 k) • e_r (boss1Theta0 k))) =
        ![(1, 0), (0, 1), (-1, 0), (0, -1)] := funext hPhi_v0
    rw [heq]
    ext i
    fin_cases i <;> simp [F_apply, F_fun]
  have hs₀_def : (1 : ℝ) =
      ‖boss1Phi (rPart 1 boss1A boss1W boss1Phase 0 (boss1Theta0 1) • e_r (boss1Theta0 1)) -
       boss1Phi (rPart 1 boss1A boss1W boss1Phase 0 (boss1Theta0 0) • e_r (boss1Theta0 0))‖ := by
    rw [hPhi_v0 1, hPhi_v0 0]
    simp [norm_pt_eq]
  -- Invert `L₀` via Cramer's rule: `‖L₀⁻¹‖ ≤ 1536`.
  let u₀ : Quad := fun k =>
    boss1DPhi (rPart 1 boss1A boss1W boss1Phase 0 (boss1Theta0 k) • e_r (boss1Theta0 k)) (e_r (boss1Theta0 k))
  have hu₀_eq : u₀ = fun k => boss1DPhi (e_r (boss1Theta0 k)) (e_r (boss1Theta0 k)) := by
    funext k; dsimp only [u₀]; rw [hrPart0, one_smul]
  have hdet_u₀ : (squareMatrix u₀).det = -64 := by rw [hu₀_eq]; exact boss1_det_L0
  have hdet_nz : (squareMatrix u₀).det ≠ 0 := by rw [hdet_u₀]; norm_num
  have hu₀_norm : ‖u₀‖ ≤ 8 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro k
    rw [hu₀_eq]; dsimp only; rw [boss1_u0 k]
    fin_cases k <;> simp [norm_pt_eq] <;> norm_num
  let L₀ : Vec4 ≃L[ℝ] Vec4 := L_op_equiv u₀ hdet_nz
  have hL₀_eq : (L₀ : Vec4 →L[ℝ] Vec4) = L_op u₀ := L_op_equiv_toCLM u₀ hdet_nz
  have hL₀_inv : ‖(L₀.symm : Vec4 →L[ℝ] Vec4)‖ ≤ 1536 := by
    have hc := norm_L_op_equiv_symm_le_cramer u₀ hdet_nz (by norm_num) hu₀_norm
    rw [hdet_u₀] at hc
    norm_num at hc
    exact hc
  -- Reusable elementary power bounds for `m ≥ 0` (shifted index `m + 31 ≥ 31`).
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h72 : ∀ n : ℕ, 72 * ((n + 30 : ℕ) : ℝ) ≤ (4 / 3 : ℝ) ^ (n + 30) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 30 = (n + 30) + 1 by omega, pow_succ]
      push_cast at ih ⊢
      linarith
  have h3_le_2 : ∀ k : ℕ, (3 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * k) := by
    intro k
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ 2) k
  have hpow_aw : ∀ m : ℕ, (2 : ℝ) ^ 50 * (3 : ℝ) ^ (m + 31) ≤ (2 : ℝ) ^ ((m + 31) ^ 2) := by
    intro m
    calc (2 : ℝ) ^ 50 * (3 : ℝ) ^ (m + 31)
        ≤ (2 : ℝ) ^ 50 * (2 : ℝ) ^ (2 * (m + 31)) :=
          mul_le_mul_of_nonneg_left (h3_le_2 _) (by positivity)
      _ = (2 : ℝ) ^ (50 + 2 * (m + 31)) := (pow_add _ _ _).symm
      _ ≤ (2 : ℝ) ^ ((m + 31) ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hpow_geom : ∀ m : ℕ, (2 : ℝ) ^ 70 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ ((m + 31) ^ 2) := by
    intro m
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hω_cast : ∀ N : ℕ, (boss1W (N + 1) : ℝ) = (2 : ℝ) ^ ((N + 31) ^ 2) := by
    intro N
    simp only [boss1W, Nat.cast_pow, Nat.cast_ofNat]
  have ha_eq : ∀ N : ℕ, boss1A (N + 1) = ((3 : ℝ) ^ (N + 31))⁻¹ := by
    intro N
    simp only [boss1A, inv_pow]
  have h3_31 : (6 * 10 ^ 14 : ℝ) ≤ (3 : ℝ) ^ 31 := by norm_num
  -- Verify stepwise conditions `h_step` for all `N ≥ 0`.
  have h_step : ∀ N ≥ 0,
      let an := boss1A (N + 1)
      let ωn := (boss1W (N + 1) : ℝ)
      let η := 2 * Real.pi * (10 ^ 5 : ℝ) * r_max / ωn
      let ρ := 16 * (1536 : ℝ) * η
      let lam := (2 * 10 ^ 6 : ℝ) * (an / 2 + 2 * Real.pi * r_max / ωn) +
                 (10 ^ 5 : ℝ) * (2 * Real.pi / ωn + 4 * r_max / (an * ωn))
      2 * Real.pi * MBound boss1A boss1W N / (an * ωn) ≤ 1 / 4 ∧
      ρ ≤ an / 2 ∧
      8 * (1536 : ℝ) * lam ≤ 1 / 2 := by
    intro N _
    dsimp only
    have hω_eq := hω_cast N
    have han_eq := ha_eq N
    have hω_pos_r : (0 : ℝ) < (boss1W (N + 1) : ℝ) := by rw [hω_eq]; positivity
    have han_pos_r : 0 < boss1A (N + 1) := ha_pos (N + 1) (by omega)
    have haw_ge : (2 : ℝ) ^ 50 ≤ boss1A (N + 1) * (boss1W (N + 1) : ℝ) := by
      rw [han_eq, hω_eq, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hpow_aw N
    have hω_ge70 : (2 : ℝ) ^ 70 ≤ (boss1W (N + 1) : ℝ) := by
      rw [hω_eq]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    refine ⟨?_, ?_, ?_⟩
    · -- (1a) `2π M_N / (a_{N+1} ω_{N+1}) ≤ 1 / 4`.
      have hM_le : MBound boss1A boss1W N ≤ (N : ℝ) * (2 : ℝ) ^ ((N + 30) ^ 2) := by
        unfold MBound
        calc ∑ n ∈ Finset.Icc 1 N, boss1A n * (boss1W n : ℝ)
            ≤ ∑ _n ∈ Finset.Icc 1 N, (2 : ℝ) ^ ((N + 30) ^ 2) := by
              refine Finset.sum_le_sum (fun n hn => ?_)
              have hnN : n ≤ N := (Finset.mem_Icc.1 hn).2
              have ha1 : boss1A n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have hw : (boss1W n : ℝ) ≤ (2 : ℝ) ^ ((N + 30) ^ 2) := by
                simp only [boss1W, Nat.cast_pow, Nat.cast_ofNat]
                exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
              calc boss1A n * (boss1W n : ℝ)
                  ≤ 1 * (2 : ℝ) ^ ((N + 30) ^ 2) := mul_le_mul ha1 hw (by positivity) (by norm_num)
                _ = (2 : ℝ) ^ ((N + 30) ^ 2) := one_mul _
          _ = (N : ℝ) * (2 : ℝ) ^ ((N + 30) ^ 2) := by simp [Finset.sum_const, Nat.card_Icc]
      have hdenom : boss1A (N + 1) * (boss1W (N + 1) : ℝ) =
          (2 / 3 : ℝ) * (4 / 3 : ℝ) ^ (N + 30) * (2 : ℝ) ^ ((N + 30) ^ 2) := by
        rw [han_eq, hω_eq]
        have h2pow : (2 : ℝ) ^ ((N + 31) ^ 2) = (2 : ℝ) * (4 : ℝ) ^ (N + 30) * (2 : ℝ) ^ ((N + 30) ^ 2) := by
          have hexp : (N + 31) ^ 2 = (N + 30) ^ 2 + 2 * (N + 30) + 1 := by ring
          rw [hexp, pow_add, pow_add, pow_one, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
          generalize (2 : ℝ) ^ ((N + 30) ^ 2) = A
          ring
        have h3pow : (3 : ℝ) ^ (N + 31) = (3 : ℝ) * (3 : ℝ) ^ (N + 30) := by
          rw [show N + 31 = (N + 30) + 1 by omega, pow_succ]; ring
        rw [h2pow, h3pow, div_pow, mul_inv]
        ring
      rw [div_le_iff₀ (mul_pos han_pos_r hω_pos_r), hdenom]
      have h72N := h72 N
      have hN_le : (N : ℝ) ≤ ((N + 30 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + 30)
      have hM_nonneg : 0 ≤ MBound boss1A boss1W N :=
        Finset.sum_nonneg (fun n _ => by dsimp [boss1A, boss1W]; positivity)
      have h1 : 2 * Real.pi * MBound boss1A boss1W N ≤ 8 * ((N + 30 : ℕ) : ℝ) * (2 : ℝ) ^ ((N + 30) ^ 2) := by
        calc 2 * Real.pi * MBound boss1A boss1W N
            ≤ 8 * MBound boss1A boss1W N := mul_le_mul_of_nonneg_right (by linarith) hM_nonneg
          _ ≤ 8 * ((N : ℝ) * (2 : ℝ) ^ ((N + 30) ^ 2)) := mul_le_mul_of_nonneg_left hM_le (by norm_num)
          _ ≤ 8 * (((N + 30 : ℕ) : ℝ) * (2 : ℝ) ^ ((N + 30) ^ 2)) := by gcongr
          _ = 8 * ((N + 30 : ℕ) : ℝ) * (2 : ℝ) ^ ((N + 30) ^ 2) := by rw [mul_assoc]
      have h2 : 8 * ((N + 30 : ℕ) : ℝ) * (2 : ℝ) ^ ((N + 30) ^ 2) ≤
          (1 / 4 : ℝ) * ((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ (N + 30) * (2 : ℝ) ^ ((N + 30) ^ 2)) := by
        have hcoef : 8 * ((N + 30 : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * ((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ (N + 30)) := by
          linarith
        calc 8 * ((N + 30 : ℕ) : ℝ) * (2 : ℝ) ^ ((N + 30) ^ 2)
            ≤ ((1 / 4 : ℝ) * ((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ (N + 30))) * (2 : ℝ) ^ ((N + 30) ^ 2) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = (1 / 4 : ℝ) * ((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ (N + 30) * (2 : ℝ) ^ ((N + 30) ^ 2)) := by
              rw [mul_assoc]
      exact h1.trans h2
    · -- (1b) `ρ ≤ a_{N+1} / 2`.
      rw [han_eq, hω_eq]
      have hnum : 16 * (1536 : ℝ) * (2 * Real.pi * (10 ^ 5 : ℝ) * r_max) ≤ (2 : ℝ) ^ 49 := by
        have h1 : 2 * Real.pi * (10 ^ 5 : ℝ) * r_max ≤ 8 * (10 ^ 5 : ℝ) * (5 / 4 : ℝ) := by
          have : 2 * Real.pi * r_max ≤ 8 * (5 / 4 : ℝ) :=
            mul_le_mul (by linarith) hr_max_le hr_max_nonneg (by norm_num)
          nlinarith
        linarith [show (16 * 1536 * (8 * 10 ^ 5 * (5 / 4)) : ℝ) ≤ 2 ^ 49 by norm_num]
      have hdiv_eq : 16 * (1536 : ℝ) * (2 * Real.pi * (10 ^ 5 : ℝ) * r_max / (2 : ℝ) ^ ((N + 31) ^ 2)) =
          (16 * (1536 : ℝ) * (2 * Real.pi * (10 ^ 5 : ℝ) * r_max)) / (2 : ℝ) ^ ((N + 31) ^ 2) := by ring
      rw [hdiv_eq, div_le_iff₀ (by positivity)]
      calc 16 * (1536 : ℝ) * (2 * Real.pi * (10 ^ 5 : ℝ) * r_max)
          ≤ (2 : ℝ) ^ 49 := hnum
        _ = ((3 : ℝ) ^ (N + 31))⁻¹ / 2 * ((2 : ℝ) ^ 50 * (3 : ℝ) ^ (N + 31)) := by
            have h3ne : (3 : ℝ) ^ (N + 31) ≠ 0 := by positivity
            have h250 : (2 : ℝ) ^ 50 = 2 * (2 : ℝ) ^ 49 := by norm_num
            rw [h250]
            calc (2 : ℝ) ^ 49 = ((3 : ℝ) ^ (N + 31))⁻¹ * (3 : ℝ) ^ (N + 31) * (2 : ℝ) ^ 49 := by
                  rw [inv_mul_cancel₀ h3ne, one_mul]
              _ = ((3 : ℝ) ^ (N + 31))⁻¹ / 2 * (2 * (2 : ℝ) ^ 49 * (3 : ℝ) ^ (N + 31)) := by ring
        _ ≤ ((3 : ℝ) ^ (N + 31))⁻¹ / 2 * (2 : ℝ) ^ ((N + 31) ^ 2) :=
            mul_le_mul_of_nonneg_left (hpow_aw N) (by positivity)
    · -- (1c) `8 * 1536 * lam ≤ 1 / 2` (four pieces, each `≤ 1 / 8`).
      have han_le : boss1A (N + 1) ≤ ((3 : ℝ) ^ 31)⁻¹ := by
        rw [han_eq]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      have ht1 : 8 * (1536 : ℝ) * ((2 * 10 ^ 6 : ℝ) * (boss1A (N + 1) / 2)) ≤ 1 / 8 := by
        have h1 : boss1A (N + 1) ≤ (6 * 10 ^ 14 : ℝ)⁻¹ :=
          han_le.trans (inv_anti₀ (by positivity) h3_31)
        calc 8 * (1536 : ℝ) * ((2 * 10 ^ 6 : ℝ) * (boss1A (N + 1) / 2))
            ≤ 8 * (1536 : ℝ) * ((2 * 10 ^ 6 : ℝ) * ((6 * 10 ^ 14 : ℝ)⁻¹ / 2)) := by gcongr
          _ ≤ 1 / 8 := by norm_num
      have ht2 : 8 * (1536 : ℝ) * ((2 * 10 ^ 6 : ℝ) * (2 * Real.pi * r_max / (boss1W (N + 1) : ℝ))) ≤ 1 / 8 := by
        have hnum : 2 * Real.pi * r_max ≤ 10 := by
          have := mul_le_mul (by linarith : 2 * Real.pi ≤ 8) hr_max_le (le_of_lt hr_max_pos) (by norm_num)
          linarith
        have hdiv : 2 * Real.pi * r_max / (boss1W (N + 1) : ℝ) ≤ 10 / (2 : ℝ) ^ 70 :=
          div_le_div₀ (by norm_num) hnum (by positivity) hω_ge70
        calc 8 * (1536 : ℝ) * ((2 * 10 ^ 6 : ℝ) * (2 * Real.pi * r_max / (boss1W (N + 1) : ℝ)))
            ≤ 8 * (1536 : ℝ) * ((2 * 10 ^ 6 : ℝ) * (10 / (2 : ℝ) ^ 70)) := by gcongr
          _ ≤ 1 / 8 := by norm_num
      have ht3 : 8 * (1536 : ℝ) * ((10 ^ 5 : ℝ) * (2 * Real.pi / (boss1W (N + 1) : ℝ))) ≤ 1 / 8 := by
        have hdiv : 2 * Real.pi / (boss1W (N + 1) : ℝ) ≤ 8 / (2 : ℝ) ^ 70 :=
          div_le_div₀ (by norm_num) (by linarith) (by positivity) hω_ge70
        calc 8 * (1536 : ℝ) * ((10 ^ 5 : ℝ) * (2 * Real.pi / (boss1W (N + 1) : ℝ)))
            ≤ 8 * (1536 : ℝ) * ((10 ^ 5 : ℝ) * (8 / (2 : ℝ) ^ 70)) := by gcongr
          _ ≤ 1 / 8 := by norm_num
      have ht4 : 8 * (1536 : ℝ) * ((10 ^ 5 : ℝ) * (4 * r_max / (boss1A (N + 1) * (boss1W (N + 1) : ℝ)))) ≤ 1 / 8 := by
        have hdiv : 4 * r_max / (boss1A (N + 1) * (boss1W (N + 1) : ℝ)) ≤ 5 / (2 : ℝ) ^ 50 :=
          div_le_div₀ (by norm_num) (by linarith) (by positivity) haw_ge
        calc 8 * (1536 : ℝ) * ((10 ^ 5 : ℝ) * (4 * r_max / (boss1A (N + 1) * (boss1W (N + 1) : ℝ))))
            ≤ 8 * (1536 : ℝ) * ((10 ^ 5 : ℝ) * (5 / (2 : ℝ) ^ 50)) := by gcongr
          _ ≤ 1 / 8 := by norm_num
      linarith
  -- Geometric majorant for `η_m`, `Δ_m`, and `δL_m`.
  have hgeom_half : Summable (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_tsum : ∑' m : ℕ, ((2 : ℝ)⁻¹) ^ m = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hinv_ω_le : ∀ m : ℕ, ((boss1W (m + 1) : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ ^ 70 * ((2 : ℝ)⁻¹) ^ m := by
    intro m
    rw [hω_cast m, inv_pow, inv_pow, ← mul_inv]
    exact inv_anti₀ (by positivity) (hpow_geom m)
  -- (2a) `Summable Δ ∧ ∑' m, Δ m < 1 / 4`.
  have h_sum_Δ :
      let Δ : ℕ → ℝ := fun m =>
        let N := 0 + m
        let an := boss1A (N + 1)
        let ωn := (boss1W (N + 1) : ℝ)
        let η := 2 * Real.pi * (10 ^ 5 : ℝ) * r_max / ωn
        let ρ := 16 * (1536 : ℝ) * η
        let lam := (2 * 10 ^ 6 : ℝ) * (an / 2 + 2 * Real.pi * r_max / ωn) +
                   (10 ^ 5 : ℝ) * (2 * Real.pi / ωn + 4 * r_max / (an * ωn))
        (10 ^ 5 + lam) * ρ + η
      Summable Δ ∧ ∑' m : ℕ, Δ m < (1 : ℝ) / 4 := by
    dsimp only
    have hΔ_le : ∀ m : ℕ,
        let an := boss1A (m + 1)
        let ωn := (boss1W (m + 1) : ℝ)
        let η := 2 * Real.pi * (10 ^ 5 : ℝ) * r_max / ωn
        let ρ := 16 * (1536 : ℝ) * η
        let lam := (2 * 10 ^ 6 : ℝ) * (an / 2 + 2 * Real.pi * r_max / ωn) +
                   (10 ^ 5 : ℝ) * (2 * Real.pi / ωn + 4 * r_max / (an * ωn))
        (10 ^ 5 + lam) * ρ + η ≤ (1 / 16 : ℝ) * ((2 : ℝ)⁻¹) ^ m := by
      intro m
      dsimp only
      have hlam_le : (2 * 10 ^ 6 : ℝ) * (boss1A (m + 1) / 2 + 2 * Real.pi * r_max / (boss1W (m + 1) : ℝ)) +
          (10 ^ 5 : ℝ) * (2 * Real.pi / (boss1W (m + 1) : ℝ) + 4 * r_max / (boss1A (m + 1) * (boss1W (m + 1) : ℝ))) ≤ 1 := by
        have hs := (h_step m (Nat.zero_le m)).2.2
        linarith
      have hη_nonneg : 0 ≤ 2 * Real.pi * (10 ^ 5 : ℝ) * r_max / (boss1W (m + 1) : ℝ) := by
        positivity
      have hη_le : 2 * Real.pi * (10 ^ 5 : ℝ) * r_max / (boss1W (m + 1) : ℝ) ≤
          (10 ^ 6 : ℝ) * ((2 : ℝ)⁻¹ ^ 70 * ((2 : ℝ)⁻¹) ^ m) := by
        have hnum : 2 * Real.pi * (10 ^ 5 : ℝ) * r_max ≤ 10 ^ 6 := by
          have := mul_le_mul (by linarith : 2 * Real.pi ≤ 8) hr_max_le hr_max_nonneg (by norm_num)
          nlinarith
        rw [div_eq_mul_inv]
        exact mul_le_mul hnum (hinv_ω_le m) (by positivity) (by positivity)
      have hfac : ((10 ^ 5 : ℝ) + 1) * (16 * 1536) + 1 ≤ (3 * 10 ^ 9 : ℝ) := by norm_num
      have hcoef : (3 * 10 ^ 9 : ℝ) * ((10 ^ 6 : ℝ) * (2 : ℝ)⁻¹ ^ 70) ≤ 1 / 16 := by norm_num
      set η := 2 * Real.pi * (10 ^ 5 : ℝ) * r_max / (boss1W (m + 1) : ℝ)
      set lam := (2 * 10 ^ 6 : ℝ) * (boss1A (m + 1) / 2 + 2 * Real.pi * r_max / (boss1W (m + 1) : ℝ)) +
                 (10 ^ 5 : ℝ) * (2 * Real.pi / (boss1W (m + 1) : ℝ) + 4 * r_max / (boss1A (m + 1) * (boss1W (m + 1) : ℝ)))
      calc (10 ^ 5 + lam) * (16 * 1536 * η) + η
          ≤ (10 ^ 5 + 1) * (16 * 1536 * η) + η := by nlinarith
        _ = ((10 ^ 5 + 1) * (16 * 1536) + 1) * η := by ring
        _ ≤ (3 * 10 ^ 9 : ℝ) * ((10 ^ 6 : ℝ) * ((2 : ℝ)⁻¹ ^ 70 * ((2 : ℝ)⁻¹) ^ m)) :=
            mul_le_mul hfac hη_le hη_nonneg (by positivity)
        _ = ((3 * 10 ^ 9 : ℝ) * ((10 ^ 6 : ℝ) * (2 : ℝ)⁻¹ ^ 70)) * ((2 : ℝ)⁻¹) ^ m := by ring
        _ ≤ (1 / 16 : ℝ) * ((2 : ℝ)⁻¹) ^ m := mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hΔ_nonneg : ∀ m : ℕ,
        0 ≤ (10 ^ 5 + ((2 * 10 ^ 6 : ℝ) * (boss1A (0 + m + 1) / 2 + 2 * Real.pi * r_max / (boss1W (0 + m + 1) : ℝ)) +
            (10 ^ 5 : ℝ) * (2 * Real.pi / (boss1W (0 + m + 1) : ℝ) + 4 * r_max / (boss1A (0 + m + 1) * (boss1W (0 + m + 1) : ℝ))))) *
            (16 * (1536 : ℝ) * (2 * Real.pi * (10 ^ 5 : ℝ) * r_max / (boss1W (0 + m + 1) : ℝ))) +
            2 * Real.pi * (10 ^ 5 : ℝ) * r_max / (boss1W (0 + m + 1) : ℝ) := by
      intro m
      have han0 : 0 ≤ boss1A (0 + m + 1) := le_of_lt (ha_pos _ (by omega))
      have hω0 : (0 : ℝ) ≤ (boss1W (0 + m + 1) : ℝ) := by positivity
      positivity
    have hΔ_le0 : ∀ m : ℕ,
        (10 ^ 5 + ((2 * 10 ^ 6 : ℝ) * (boss1A (0 + m + 1) / 2 + 2 * Real.pi * r_max / (boss1W (0 + m + 1) : ℝ)) +
            (10 ^ 5 : ℝ) * (2 * Real.pi / (boss1W (0 + m + 1) : ℝ) + 4 * r_max / (boss1A (0 + m + 1) * (boss1W (0 + m + 1) : ℝ))))) *
            (16 * (1536 : ℝ) * (2 * Real.pi * (10 ^ 5 : ℝ) * r_max / (boss1W (0 + m + 1) : ℝ))) +
            2 * Real.pi * (10 ^ 5 : ℝ) * r_max / (boss1W (0 + m + 1) : ℝ) ≤
          (1 / 16 : ℝ) * ((2 : ℝ)⁻¹) ^ m := by
      intro m
      rw [Nat.zero_add]
      exact hΔ_le m
    have hmaj : Summable (fun m : ℕ => (1 / 16 : ℝ) * ((2 : ℝ)⁻¹) ^ m) := hgeom_half.mul_left _
    have hsumm : Summable (fun m : ℕ =>
        (10 ^ 5 + ((2 * 10 ^ 6 : ℝ) * (boss1A (0 + m + 1) / 2 + 2 * Real.pi * r_max / (boss1W (0 + m + 1) : ℝ)) +
            (10 ^ 5 : ℝ) * (2 * Real.pi / (boss1W (0 + m + 1) : ℝ) + 4 * r_max / (boss1A (0 + m + 1) * (boss1W (0 + m + 1) : ℝ))))) *
            (16 * (1536 : ℝ) * (2 * Real.pi * (10 ^ 5 : ℝ) * r_max / (boss1W (0 + m + 1) : ℝ))) +
            2 * Real.pi * (10 ^ 5 : ℝ) * r_max / (boss1W (0 + m + 1) : ℝ)) :=
      Summable.of_nonneg_of_le hΔ_nonneg hΔ_le0 hmaj
    refine ⟨hsumm, ?_⟩
    have hts := hsumm.tsum_le_tsum hΔ_le0 hmaj
    rw [tsum_mul_left, hgeom_tsum] at hts
    linarith
  -- (2b) `Summable δL ∧ (∑' m, δL m) * 1536 ≤ 1 / 2`.
  have h_sum_L :
      let δL : ℕ → ℝ := fun m =>
        let N := 0 + m
        let ωn := (boss1W (N + 1) : ℝ)
        let η := 2 * Real.pi * (10 ^ 5 : ℝ) * r_max / ωn
        let ρ := 16 * (1536 : ℝ) * η
        4 * (3 * 10 ^ 6 : ℝ) * (ρ + 2 * Real.pi / ωn)
      Summable δL ∧ (∑' m : ℕ, δL m) * (1536 : ℝ) ≤ 1 / 2 := by
    dsimp only
    have hδL_le : ∀ m : ℕ,
        4 * (3 * 10 ^ 6 : ℝ) *
          (16 * (1536 : ℝ) * (2 * Real.pi * (10 ^ 5 : ℝ) * r_max / (boss1W (0 + m + 1) : ℝ)) +
           2 * Real.pi / (boss1W (0 + m + 1) : ℝ)) ≤ (1 / 10000 : ℝ) * ((2 : ℝ)⁻¹) ^ m := by
      intro m
      rw [Nat.zero_add]
      have hnum : 4 * (3 * 10 ^ 6 : ℝ) * (16 * (1536 : ℝ) * (2 * Real.pi * (10 ^ 5 : ℝ) * r_max) + 2 * Real.pi) ≤
          (10 ^ 18 : ℝ) := by
        have h1 : 2 * Real.pi * r_max ≤ 10 := by
          have := mul_le_mul (by linarith : 2 * Real.pi ≤ 8) hr_max_le hr_max_nonneg (by norm_num)
          linarith
        nlinarith [Real.pi_lt_four]
      have hrew : 4 * (3 * 10 ^ 6 : ℝ) *
          (16 * (1536 : ℝ) * (2 * Real.pi * (10 ^ 5 : ℝ) * r_max / (boss1W (m + 1) : ℝ)) +
           2 * Real.pi / (boss1W (m + 1) : ℝ)) =
          (4 * (3 * 10 ^ 6 : ℝ) * (16 * (1536 : ℝ) * (2 * Real.pi * (10 ^ 5 : ℝ) * r_max) + 2 * Real.pi)) *
            ((boss1W (m + 1) : ℝ))⁻¹ := by ring
      rw [hrew]
      have hinv_ω_80 : ((boss1W (m + 1) : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ ^ 80 * ((2 : ℝ)⁻¹) ^ m := by
        rw [hω_cast m, inv_pow, inv_pow, ← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
      have hcoef : (10 ^ 18 : ℝ) * (2 : ℝ)⁻¹ ^ 80 ≤ 1 / 10000 := by norm_num
      calc (4 * (3 * 10 ^ 6 : ℝ) * (16 * (1536 : ℝ) * (2 * Real.pi * (10 ^ 5 : ℝ) * r_max) + 2 * Real.pi)) *
              ((boss1W (m + 1) : ℝ))⁻¹
          ≤ (10 ^ 18 : ℝ) * ((2 : ℝ)⁻¹ ^ 80 * ((2 : ℝ)⁻¹) ^ m) :=
            mul_le_mul hnum hinv_ω_80 (by positivity) (by positivity)
        _ = ((10 ^ 18 : ℝ) * (2 : ℝ)⁻¹ ^ 80) * ((2 : ℝ)⁻¹) ^ m := by ring
        _ ≤ (1 / 10000 : ℝ) * ((2 : ℝ)⁻¹) ^ m := mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hmaj : Summable (fun m : ℕ => (1 / 10000 : ℝ) * ((2 : ℝ)⁻¹) ^ m) := hgeom_half.mul_left _
    have hsumm : Summable (fun m : ℕ =>
        4 * (3 * 10 ^ 6 : ℝ) *
          (16 * (1536 : ℝ) * (2 * Real.pi * (10 ^ 5 : ℝ) * r_max / (boss1W (0 + m + 1) : ℝ)) +
           2 * Real.pi / (boss1W (0 + m + 1) : ℝ))) :=
      Summable.of_nonneg_of_le (fun m => by positivity) hδL_le hmaj
    refine ⟨hsumm, ?_⟩
    have hts := hsumm.tsum_le_tsum hδL_le hmaj
    have hmaj_sum : ∑' m : ℕ, (1 / 10000 : ℝ) * ((2 : ℝ)⁻¹) ^ m = 2 / 10000 := by
      rw [tsum_mul_left, hgeom_tsum]; ring
    rw [hmaj_sum] at hts
    linarith
  -- (2c) `Summable (2π / ω_{m+1})`.
  have h_sum_ω : Summable (fun m : ℕ => 2 * Real.pi / (boss1W (0 + m + 1) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (hgeom_half.mul_left (8 * (2 : ℝ)⁻¹ ^ 70))
    simp only [Nat.zero_add]
    rw [div_eq_mul_inv]
    calc 2 * Real.pi * ((boss1W (m + 1) : ℝ))⁻¹
        ≤ 8 * ((2 : ℝ)⁻¹ ^ 70 * ((2 : ℝ)⁻¹) ^ m) :=
          mul_le_mul (by linarith) (hinv_ω_le m) (by positivity) (by norm_num)
      _ = 8 * (2 : ℝ)⁻¹ ^ 70 * ((2 : ℝ)⁻¹) ^ m := by ring
  -- Invoke Theorem 3.1 (`theorem_boss1_radial_picket`) at `N₀ = 0`!
  exact theorem_boss1_radial_picket
    (R₀ := 1) (a := boss1A) (ω := boss1W) (φ := boss1Phase)
    ha_pos hω_pos ha_sum_val.1
    (r_min := r_min) (r_max := r_max) rfl rfl hr_min_pos
    (Φ := boss1Phi) (dΦ := boss1DPhi)
    (K₁ := 10 ^ 5) (K₂ := 2 * 10 ^ 6) (K_Lip := 3 * 10 ^ 6)
    (by positivity) (by positivity) (by positivity)
    hasFDerivAt_boss1Phi hK1 hK2 hKLip
    0 boss1Theta0 hQ₀ L₀ hL₀_eq
    (C₀ := 1536) (s₀ := 1) (by norm_num) hL₀_inv hs₀_def (by norm_num)
    h_step h_sum_Δ h_sum_L h_sum_ω

end ToeplitzPicket
