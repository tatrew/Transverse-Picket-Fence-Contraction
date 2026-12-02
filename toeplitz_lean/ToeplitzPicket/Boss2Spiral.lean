import ToeplitzPicket.Boss1Weierstrass
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Finite.Basic

namespace ToeplitzPicket

/-! ## Euclidean Norm, Polar Angle, and Spiral Coil Gap -/

/-- Euclidean norm `‖(x, y)‖₂ = √(x² + y²)`. -/
noncomputable def euclNorm (p : Pt) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

/-- Polar argument of `p = (x, y)` via `Complex.arg`. -/
noncomputable def argPt (p : Pt) : ℝ := Complex.arg ⟨p.1, p.2⟩

lemma euclNorm_nonneg (p : Pt) : 0 ≤ euclNorm p := Real.sqrt_nonneg _

lemma euclNorm_sq (p : Pt) : euclNorm p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma euclNorm_pos_of_ne_zero {p : Pt} (hp : p ≠ 0) : 0 < euclNorm p := by
  unfold euclNorm
  apply Real.sqrt_pos.2
  by_contra h
  push_neg at h
  have h1 : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have h2 : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hp1 : p.1 = 0 := sq_eq_zero_iff.1 h1
  have hp2 : p.2 = 0 := sq_eq_zero_iff.1 h2
  exact hp (Prod.ext hp1 hp2)

lemma norm_le_euclNorm (p : Pt) : ‖p‖ ≤ euclNorm p := by
  rw [norm_pt_eq]
  apply max_le
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2])
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1])

lemma euclNorm_le_two_mul_norm (p : Pt) : euclNorm p ≤ 2 * ‖p‖ := by
  have h1 : |p.1| ≤ ‖p‖ := abs_fst_le_norm p
  have h2 : |p.2| ≤ ‖p‖ := abs_snd_le_norm p
  have hsq1 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs p.1]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs p.2]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  unfold euclNorm
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

lemma euclNorm_smul {c : ℝ} (hc : 0 ≤ c) (p : Pt) : euclNorm (c • p) = c * euclNorm p := by
  unfold euclNorm
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have heq : (c * p.1) ^ 2 + (c * p.2) ^ 2 = c ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by ring
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma mem_disk_iff_euclNorm {p : Pt} {R : ℝ} (hR : 0 ≤ R) : p ∈ disk R ↔ euclNorm p ≤ R := by
  change p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 ↔ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ R
  rw [Real.sqrt_le_left hR]

lemma euclNorm_eq_complex_norm (p : Pt) : euclNorm p = ‖(⟨p.1, p.2⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.normSq_apply]
  unfold euclNorm
  ring_nf

lemma polar_repr {p : Pt} (hp : p ≠ 0) : euclNorm p • e_r (argPt p) = p := by
  set z : ℂ := ⟨p.1, p.2⟩
  have hz : z ≠ 0 := by
    intro h
    exact hp (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  have hnorm : ‖z‖ = euclNorm p := (euclNorm_eq_complex_norm p).symm
  have hpos : 0 < euclNorm p := euclNorm_pos_of_ne_zero hp
  have hcos : Real.cos (argPt p) = p.1 / euclNorm p := by
    simpa [argPt, z, hnorm] using Complex.cos_arg hz
  have hsin : Real.sin (argPt p) = p.2 / euclNorm p := by
    simpa [argPt, z, hnorm] using Complex.sin_arg z
  apply Prod.ext
  · change euclNorm p * Real.cos (argPt p) = p.1
    rw [hcos, mul_div_cancel₀ _ (ne_of_gt hpos)]
  · change euclNorm p * Real.sin (argPt p) = p.2
    rw [hsin, mul_div_cancel₀ _ (ne_of_gt hpos)]

lemma e_θ_argPt {p : Pt} (hp : p ≠ 0) : e_θ (argPt p) = (euclNorm p)⁻¹ • rot90 p := by
  set z : ℂ := ⟨p.1, p.2⟩
  have hz : z ≠ 0 := by
    intro h
    exact hp (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  have hnorm : ‖z‖ = euclNorm p := (euclNorm_eq_complex_norm p).symm
  have hcos : Real.cos (argPt p) = p.1 / euclNorm p := by
    simpa [argPt, z, hnorm] using Complex.cos_arg hz
  have hsin : Real.sin (argPt p) = p.2 / euclNorm p := by
    simpa [argPt, z, hnorm] using Complex.sin_arg z
  apply Prod.ext
  · change -Real.sin (argPt p) = (euclNorm p)⁻¹ * (-p.2)
    rw [hsin]; ring
  · change Real.cos (argPt p) = (euclNorm p)⁻¹ * p.1
    rw [hcos]; ring

/-- Coil gap at radius `r > 0` for a spiral arm `σ(θ) = g(θ) e_r(θ)` defined on `[θ₀, ∞)`:
`Δ(r) = sup { 2π |g'(θ)| : θ ≥ θ₀ + 2π, g(θ + 2π) ≤ r ≤ g(θ - 2π) }`. -/
noncomputable def coilGap (g g' : ℝ → ℝ) (θ₀ r : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ θ ≥ θ₀ + 2 * Real.pi,
    g (θ + 2 * Real.pi) ≤ r ∧ r ≤ g (θ - 2 * Real.pi) ∧ y = 2 * Real.pi * |g' θ| }

lemma coilGap_nonneg (g g' : ℝ → ℝ) (θ₀ r : ℝ) : 0 ≤ coilGap g g' θ₀ r := by
  apply Real.sSup_nonneg
  rintro y ⟨θ, _, _, _, rfl⟩
  positivity

lemma le_coilGap {g g' : ℝ → ℝ} {θ₀ r θ : ℝ}
    (hg'_anti : AntitoneOn (fun t => |g' t|) (Set.Ici θ₀))
    (hθ : θ₀ + 2 * Real.pi ≤ θ)
    (hlo : g (θ + 2 * Real.pi) ≤ r) (hhi : r ≤ g (θ - 2 * Real.pi)) :
    2 * Real.pi * |g' θ| ≤ coilGap g g' θ₀ r := by
  apply le_csSup
  · refine ⟨2 * Real.pi * |g' θ₀|, ?_⟩
    rintro y ⟨t, ht, _, _, rfl⟩
    have ht0 : θ₀ ≤ t := by linarith [Real.pi_pos]
    have hle : |g' t| ≤ |g' θ₀| := hg'_anti (Set.mem_Ici.2 le_rfl) ht0 ht0
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  · exact ⟨θ, hθ, hlo, hhi, rfl⟩

lemma coilGap_le {g g' : ℝ → ℝ} {θ₀ r B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ θ ≥ θ₀ + 2 * Real.pi, g (θ + 2 * Real.pi) ≤ r → r ≤ g (θ - 2 * Real.pi) →
      2 * Real.pi * |g' θ| ≤ B) :
    coilGap g g' θ₀ r ≤ B := by
  apply Real.sSup_le _ hB
  rintro y ⟨θ, hθ, hlo, hhi, rfl⟩
  exact hbound θ hθ hlo hhi

/-! ## Coil-Picking and One-Shot Arc Contraction Lemmas -/

/-- Given `rt ∈ (0, g(θ₀ + 4π))` and any polar angle `θt`, there exists a coil point `θ* ≥ θ₀ + 2π`
congruent to `θt (mod 2π)` such that for every `δ ∈ [-1/2, 1/2]`, `θ* + δ ≥ θ₀`,
`|g(θ* + δ) - rt| ≤ coilGap g g' θ₀ rt`, and `|g'(θ* + δ)| ≤ coilGap g g' θ₀ rt`. -/
lemma exists_coil_point
    {g g' : ℝ → ℝ} {θ₀ : ℝ}
    (hg_deriv : ∀ θ ≥ θ₀, HasDerivAt g (g' θ) θ)
    (hg_anti : StrictAntiOn g (Set.Ici θ₀))
    (hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0))
    (hg'_anti : AntitoneOn (fun θ => |g' θ|) (Set.Ici θ₀))
    {rt : ℝ} (hrt_pos : 0 < rt) (hrt_lt : rt < g (θ₀ + 4 * Real.pi)) (θt : ℝ) :
    ∃ (θStar : ℝ) (m : ℤ),
      θStar = θt + (m : ℝ) * (2 * Real.pi) ∧
      θ₀ + 2 * Real.pi ≤ θStar ∧
      ∀ δ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        θ₀ ≤ θStar + δ ∧
        |g (θStar + δ) - rt| ≤ coilGap g g' θ₀ rt ∧
        |g' (θStar + δ)| ≤ coilGap g g' θ₀ rt := by
  -- Find `θ_r ≥ θ₀ + 4π` with `g θ_r = rt` via IVT.
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 hg_tendsto) rt hrt_pos
  set T₁ : ℝ := max T (θ₀ + 4 * Real.pi)
  have hT₁_ge : θ₀ + 4 * Real.pi ≤ T₁ := le_max_right _ _
  have hgT₁ : g T₁ < rt := by
    have hdist := hT T₁ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (abs_lt.1 hdist).2
  have hcont : ContinuousOn g (Set.Icc (θ₀ + 4 * Real.pi) T₁) := by
    intro θ hθ
    have hθ0 : θ₀ ≤ θ := by linarith [hθ.1, Real.pi_pos]
    exact (hg_deriv θ hθ0).continuousAt.continuousWithinAt
  have hmem : rt ∈ Set.Icc (g T₁) (g (θ₀ + 4 * Real.pi)) := ⟨le_of_lt hgT₁, le_of_lt hrt_lt⟩
  obtain ⟨θ_r, hθ_r_mem, hθ_r_eq⟩ := intermediate_value_Icc' hT₁_ge hcont hmem
  have hθ_r_ge : θ₀ + 4 * Real.pi ≤ θ_r := hθ_r_mem.1
  -- Pick `m : ℤ` so `θStar := θt + 2π m ∈ (θ_r - π, θ_r + π]`.
  set m : ℤ := ⌊(θ_r + Real.pi - θt) / (2 * Real.pi)⌋
  set θStar : ℝ := θt + (m : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hm_le : (m : ℝ) * (2 * Real.pi) ≤ θ_r + Real.pi - θt :=
    (le_div_iff₀ h2pi).1 (Int.floor_le _)
  have hm_gt : θ_r + Real.pi - θt < ((m : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).1 (Int.lt_floor_add_one _)
  have hθStar_hi : θStar ≤ θ_r + Real.pi := by simp only [θStar]; linarith
  have hθStar_lo : θ_r - Real.pi < θStar := by simp only [θStar]; linarith
  have hθStar_ge : θ₀ + 2 * Real.pi ≤ θStar := by linarith [Real.pi_pos]
  -- Evaluate `coilGap` at `θ_ref := θ_r - 2π`.
  set θ_ref : ℝ := θ_r - 2 * Real.pi
  have hθ_ref_ge : θ₀ + 2 * Real.pi ≤ θ_ref := by linarith
  have hθ_ref_0 : θ₀ ≤ θ_ref := by linarith [Real.pi_pos]
  have hgap_ref : 2 * Real.pi * |g' θ_ref| ≤ coilGap g g' θ₀ rt := by
    refine le_coilGap hg'_anti hθ_ref_ge ?_ ?_
    · have : θ_ref + 2 * Real.pi = θ_r := by ring
      rw [this, hθ_r_eq]
    · have hle : θ_ref - 2 * Real.pi ≤ θ_r := by linarith [Real.pi_pos]
      have h0 : θ₀ ≤ θ_ref - 2 * Real.pi := by linarith
      have hθr0 : θ₀ ≤ θ_r := by linarith [Real.pi_pos]
      have := hg_anti.antitoneOn h0 hθr0 hle
      rwa [hθ_r_eq] at this
  refine ⟨θStar, m, rfl, hθStar_ge, fun δ hδ => ?_⟩
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hθδ_ge_ref : θ_ref ≤ θStar + δ := by linarith [hδ.1]
  have hθδ_ge0 : θ₀ ≤ θStar + δ := le_trans hθ_ref_0 hθδ_ge_ref
  have hg'_le : |g' (θStar + δ)| ≤ |g' θ_ref| := hg'_anti hθ_ref_0 hθδ_ge0 hθδ_ge_ref
  have hdist_r : |θStar + δ - θ_r| ≤ 2 * Real.pi := by
    rw [abs_le]
    constructor <;> linarith [hδ.1, hδ.2]
  -- MVT on `[θ_ref, ∞)` between `θ_r` and `θStar + δ`.
  have hg_diff : |g (θStar + δ) - rt| ≤ |g' θ_ref| * |θStar + δ - θ_r| := by
    rw [← hθ_r_eq]
    have h := (convex_Ici θ_ref).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := g')
      (fun x hx => (hg_deriv x (le_trans hθ_ref_0 hx)).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hg'_anti hθ_ref_0 (le_trans hθ_ref_0 hx) hx)
      (show θ_r ∈ Set.Ici θ_ref by change θ_ref ≤ θ_r; linarith [Real.pi_pos])
      (show θStar + δ ∈ Set.Ici θ_ref from hθδ_ge_ref)
    simpa [Real.norm_eq_abs] using h
  refine ⟨hθδ_ge0, ?_, ?_⟩
  · calc |g (θStar + δ) - rt|
        ≤ |g' θ_ref| * |θStar + δ - θ_r| := hg_diff
      _ ≤ |g' θ_ref| * (2 * Real.pi) := mul_le_mul_of_nonneg_left hdist_r (abs_nonneg _)
      _ = 2 * Real.pi * |g' θ_ref| := mul_comm _ _
      _ ≤ coilGap g g' θ₀ rt := hgap_ref
  · calc |g' (θStar + δ)| ≤ |g' θ_ref| := hg'_le
      _ ≤ 2 * Real.pi * |g' θ_ref| := by nlinarith [abs_nonneg (g' θ_ref)]
      _ ≤ coilGap g g' θ₀ rt := hgap_ref

/-- **One-Shot Spiral Arc Error & Lipschitz Estimate**:
For `τ(s) = g(θ* + s/rt) e_r(θt + s/rt)` and `C(s) = Φ(τ(s))` on `[-h, h]` with `h ≤ rt / 2`,
the remainder `E(s) = C(s) - Φ(rt e_r(θt)) - s dΦ_{w}(e_θ(θt))` satisfies
`‖E(0)‖ ≤ K₁ Δ` and `‖E(s₁) - E(s₂)‖ ≤ (K₂ (Δ + h) + K₁ (2 Δ / rt + h / rt)) |s₁ - s₂|`. -/
lemma spiral_arc_error_and_lipschitz
    {Φ : Pt → Pt} {dΦ : Pt → (Pt →L[ℝ] Pt)} {R_dom K₁ K₂ : ℝ}
    (hK₁_nonneg : 0 ≤ K₁) (hK₂_nonneg : 0 ≤ K₂)
    (hΦ : ∀ p, HasFDerivAt Φ (dΦ p) p)
    (hK₁ : ∀ p ∈ disk R_dom, ‖dΦ p‖ ≤ K₁)
    (hK₂ : ∀ p ∈ disk R_dom, ∀ q ∈ disk R_dom, ‖dΦ p - dΦ q‖ ≤ K₂ * ‖p - q‖)
    {g g' : ℝ → ℝ} {θ₀ : ℝ}
    (hg_deriv : ∀ θ ≥ θ₀, HasDerivAt g (g' θ) θ)
    (hg_pos : ∀ θ ≥ θ₀, 0 < g θ)
    {rt θt θStar Δ h : ℝ}
    (hrt_pos : 0 < rt) (hΔ_nonneg : 0 ≤ Δ) (hh_nonneg : 0 ≤ h) (hh_le : h ≤ rt / 2)
    (hR_dom : rt + Δ ≤ R_dom)
    (hcoil : ∀ δ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      θ₀ ≤ θStar + δ ∧ |g (θStar + δ) - rt| ≤ Δ ∧ |g' (θStar + δ)| ≤ Δ) :
    let w : Pt := rt • e_r θt
    let u : Pt := dΦ w (e_θ θt)
    let C : ℝ → Pt := fun s => Φ (g (θStar + s / rt) • e_r (θt + s / rt))
    ‖C 0 - Φ w‖ ≤ K₁ * Δ ∧
    ∀ s₁ ∈ Set.Icc (-h) h, ∀ s₂ ∈ Set.Icc (-h) h,
      ‖(C s₁ - Φ w - s₁ • u) - (C s₂ - Φ w - s₂ • u)‖ ≤
        (K₂ * (Δ + h) + K₁ * (2 * Δ / rt + h / rt)) * |s₁ - s₂| := by
  intro w u C
  have hw_disk : w ∈ disk R_dom := mem_disk_polar (le_of_lt hrt_pos) (by linarith) θt
  have hδ_mem : ∀ s ∈ Set.Icc (-h) h, s / rt ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro s hs
    constructor
    · rw [le_div_iff₀ hrt_pos]; linarith [hs.1]
    · rw [div_le_iff₀ hrt_pos]; linarith [hs.2]
  have hτ_disk : ∀ s ∈ Set.Icc (-h) h, g (θStar + s / rt) • e_r (θt + s / rt) ∈ disk R_dom := by
    intro s hs
    have hc := hcoil (s / rt) (hδ_mem s hs)
    have hg0 : 0 ≤ g (θStar + s / rt) := le_of_lt (hg_pos _ hc.1)
    have hgR : g (θStar + s / rt) ≤ R_dom := by
      have := (abs_le.1 hc.2.1).2
      linarith
    exact mem_disk_polar hg0 hgR _
  -- Bound at `s = 0`.
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-h) h := ⟨by linarith, by linarith⟩
  have hC0 : ‖C 0 - Φ w‖ ≤ K₁ * Δ := by
    have hc0 := hcoil 0 (by simpa using hδ_mem 0 h0_mem)
    have hτ0_diff : ‖g (θStar + 0 / rt) • e_r (θt + 0 / rt) - w‖ ≤ Δ := by
      have heq : g (θStar + 0 / rt) • e_r (θt + 0 / rt) - w = (g θStar - rt) • e_r θt := by
        simp [w, sub_smul]
      rw [heq, norm_smul, Real.norm_eq_abs]
      calc |g θStar - rt| * ‖e_r θt‖ ≤ Δ * 1 :=
            mul_le_mul (by simpa using hc0.2.1) (norm_e_r_le θt) (norm_nonneg _) hΔ_nonneg
        _ = Δ := mul_one _
    calc ‖C 0 - Φ w‖ ≤ K₁ * ‖g (θStar + 0 / rt) • e_r (θt + 0 / rt) - w‖ :=
          norm_Phi_sub_le_on_disk hΦ hK₁ (hτ_disk 0 h0_mem) hw_disk
      _ ≤ K₁ * Δ := mul_le_mul_of_nonneg_left hτ0_diff hK₁_nonneg
  -- Lipschitz bound via MVT on `E(s) = C(s) - Φ w - s • u` over `Set.Icc (-h) h`.
  refine ⟨hC0, ?_⟩
  set E : ℝ → Pt := fun s => C s - Φ w - s • u
  set E' : ℝ → Pt := fun s =>
    dΦ (g (θStar + s / rt) • e_r (θt + s / rt))
      ((g' (θStar + s / rt) / rt) • e_r (θt + s / rt) +
       (g (θStar + s / rt) / rt) • e_θ (θt + s / rt)) - u
  have hE_deriv : ∀ s ∈ Set.Icc (-h) h, HasDerivAt E (E' s) s := by
    intro s hs
    have hc := hcoil (s / rt) (hδ_mem s hs)
    have hdiv : HasDerivAt (fun t : ℝ => t / rt) (1 / rt) s := by
      simpa using (hasDerivAt_id s).div_const rt
    have harg1 : HasDerivAt (fun t : ℝ => θStar + t / rt) (1 / rt) s := hdiv.const_add θStar
    have harg2 : HasDerivAt (fun t : ℝ => θt + t / rt) (1 / rt) s := hdiv.const_add θt
    have hg_d : HasDerivAt (fun t : ℝ => g (θStar + t / rt)) (g' (θStar + s / rt) / rt) s := by
      have h : HasDerivAt (g ∘ fun t : ℝ => θStar + t / rt) (g' (θStar + s / rt) * (1 / rt)) s :=
        (hg_deriv (θStar + s / rt) hc.1).comp s harg1
      rw [mul_one_div] at h
      exact h
    have her_d : HasDerivAt (fun t : ℝ => e_r (θt + t / rt)) ((1 / rt) • e_θ (θt + s / rt)) s := by
      have hcos := harg2.cos
      have hsin := harg2.sin
      have hp : HasDerivAt (fun t : ℝ => e_r (θt + t / rt))
          (-Real.sin (θt + s / rt) * (1 / rt), Real.cos (θt + s / rt) * (1 / rt)) s :=
        hcos.prodMk hsin
      have hdeq : (-Real.sin (θt + s / rt) * (1 / rt), Real.cos (θt + s / rt) * (1 / rt)) =
          (1 / rt) • e_θ (θt + s / rt) := by
        apply Prod.ext <;> simp [e_θ] <;> ring
      rw [hdeq] at hp
      exact hp
    have hτ_d : HasDerivAt (fun t : ℝ => g (θStar + t / rt) • e_r (θt + t / rt))
        ((g' (θStar + s / rt) / rt) • e_r (θt + s / rt) +
         (g (θStar + s / rt) / rt) • e_θ (θt + s / rt)) s := by
      have h := hg_d.smul her_d
      have hdeq : g (θStar + s / rt) • ((1 / rt) • e_θ (θt + s / rt)) +
          (g' (θStar + s / rt) / rt) • e_r (θt + s / rt) =
          (g' (θStar + s / rt) / rt) • e_r (θt + s / rt) +
          (g (θStar + s / rt) / rt) • e_θ (θt + s / rt) := by
        apply Prod.ext <;> simp <;> ring
      rw [hdeq] at h
      exact h
    have hC_d := (hΦ _).comp_hasDerivAt s hτ_d
    have hlin_d : HasDerivAt (fun t : ℝ => t • u) u s := by
      simpa using (hasDerivAt_id s).smul_const u
    exact (hC_d.sub_const (Φ w)).sub hlin_d
  have hE'_bound : ∀ s ∈ Set.Icc (-h) h, ‖E' s‖ ≤ K₂ * (Δ + h) + K₁ * (2 * Δ / rt + h / rt) := by
    intro s hs
    have hc := hcoil (s / rt) (hδ_mem s hs)
    set τs := g (θStar + s / rt) • e_r (θt + s / rt)
    set τ's := (g' (θStar + s / rt) / rt) • e_r (θt + s / rt) +
               (g (θStar + s / rt) / rt) • e_θ (θt + s / rt)
    have hs_abs : |s| ≤ h := abs_le.2 hs
    -- `‖τs - w‖ ≤ Δ + h`.
    have hτ_diff : ‖τs - w‖ ≤ Δ + h := by
      have hsplit : τs - w = (g (θStar + s / rt) - rt) • e_r (θt + s / rt) +
          rt • (e_r (θt + s / rt) - e_r θt) := by
        simp only [τs, w, sub_smul, smul_sub]; abel
      rw [hsplit]
      have ht1 : ‖(g (θStar + s / rt) - rt) • e_r (θt + s / rt)‖ ≤ Δ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |g (θStar + s / rt) - rt| * ‖e_r (θt + s / rt)‖ ≤ Δ * 1 :=
              mul_le_mul hc.2.1 (norm_e_r_le _) (norm_nonneg _) hΔ_nonneg
          _ = Δ := mul_one _
      have ht2 : ‖rt • (e_r (θt + s / rt) - e_r θt)‖ ≤ h := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrt_pos]
        have hsub : |(θt + s / rt) - θt| = |s| / rt := by
          rw [add_sub_cancel_left, abs_div, abs_of_pos hrt_pos]
        calc rt * ‖e_r (θt + s / rt) - e_r θt‖ ≤ rt * (|s| / rt) :=
              mul_le_mul_of_nonneg_left (hsub ▸ norm_e_r_sub_le _ _) (le_of_lt hrt_pos)
          _ = |s| := mul_div_cancel₀ _ (ne_of_gt hrt_pos)
          _ ≤ h := hs_abs
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    -- `‖τ's - e_θ θt‖ ≤ 2 Δ / rt + h / rt`.
    have hτ'_diff : ‖τ's - e_θ θt‖ ≤ 2 * Δ / rt + h / rt := by
      have hsplit : τ's - e_θ θt =
          (g' (θStar + s / rt) / rt) • e_r (θt + s / rt) +
          ((g (θStar + s / rt) - rt) / rt) • e_θ (θt + s / rt) +
          (e_θ (θt + s / rt) - e_θ θt) := by
        apply Prod.ext <;> simp [τ's, sub_div, div_self (ne_of_gt hrt_pos)] <;> ring
      rw [hsplit]
      have ha1 : ‖(g' (θStar + s / rt) / rt) • e_r (θt + s / rt)‖ ≤ Δ / rt := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hrt_pos]
        calc |g' (θStar + s / rt)| / rt * ‖e_r (θt + s / rt)‖ ≤ (Δ / rt) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right hc.2.2 (le_of_lt hrt_pos))
                (norm_e_r_le _) (norm_nonneg _) (by positivity)
          _ = Δ / rt := mul_one _
      have ha2 : ‖((g (θStar + s / rt) - rt) / rt) • e_θ (θt + s / rt)‖ ≤ Δ / rt := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hrt_pos]
        calc |g (θStar + s / rt) - rt| / rt * ‖e_θ (θt + s / rt)‖ ≤ (Δ / rt) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right hc.2.1 (le_of_lt hrt_pos))
                (norm_e_θ_le _) (norm_nonneg _) (by positivity)
          _ = Δ / rt := mul_one _
      have ha3 : ‖e_θ (θt + s / rt) - e_θ θt‖ ≤ h / rt := by
        have hsub : |(θt + s / rt) - θt| = |s| / rt := by
          rw [add_sub_cancel_left, abs_div, abs_of_pos hrt_pos]
        calc ‖e_θ (θt + s / rt) - e_θ θt‖ ≤ |s| / rt := hsub ▸ norm_e_θ_sub_le _ _
          _ ≤ h / rt := div_le_div_of_nonneg_right hs_abs (le_of_lt hrt_pos)
      have htri : ‖(g' (θStar + s / rt) / rt) • e_r (θt + s / rt) +
          ((g (θStar + s / rt) - rt) / rt) • e_θ (θt + s / rt) +
          (e_θ (θt + s / rt) - e_θ θt)‖ ≤
          ‖(g' (θStar + s / rt) / rt) • e_r (θt + s / rt)‖ +
          ‖((g (θStar + s / rt) - rt) / rt) • e_θ (θt + s / rt)‖ +
          ‖e_θ (θt + s / rt) - e_θ θt‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsum : ‖(g' (θStar + s / rt) / rt) • e_r (θt + s / rt)‖ +
          ‖((g (θStar + s / rt) - rt) / rt) • e_θ (θt + s / rt)‖ +
          ‖e_θ (θt + s / rt) - e_θ θt‖ ≤ 2 * Δ / rt + h / rt := by
        calc ‖(g' (θStar + s / rt) / rt) • e_r (θt + s / rt)‖ +
              ‖((g (θStar + s / rt) - rt) / rt) • e_θ (θt + s / rt)‖ +
              ‖e_θ (θt + s / rt) - e_θ θt‖
            ≤ Δ / rt + Δ / rt + h / rt := add_le_add (add_le_add ha1 ha2) ha3
          _ = 2 * Δ / rt + h / rt := by ring
      exact htri.trans hsum
    -- Combine into `E' s = (dΦ τs - dΦ w)(e_θ θt) + dΦ τs (τ's - e_θ θt)`.
    have hE'eq : E' s = (dΦ τs - dΦ w) (e_θ θt) + dΦ τs (τ's - e_θ θt) := by
      simp only [E', u, τs, τ's, sub_apply, map_sub]
      abel
    rw [hE'eq]
    have hb1 : ‖(dΦ τs - dΦ w) (e_θ θt)‖ ≤ K₂ * (Δ + h) := by
      calc ‖(dΦ τs - dΦ w) (e_θ θt)‖
          ≤ ‖dΦ τs - dΦ w‖ * ‖e_θ θt‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K₂ * ‖τs - w‖) * 1 :=
            mul_le_mul (hK₂ τs (hτ_disk s hs) w hw_disk) (norm_e_θ_le θt) (norm_nonneg _) (by positivity)
        _ = K₂ * ‖τs - w‖ := mul_one _
        _ ≤ K₂ * (Δ + h) := mul_le_mul_of_nonneg_left hτ_diff hK₂_nonneg
    have hb2 : ‖dΦ τs (τ's - e_θ θt)‖ ≤ K₁ * (2 * Δ / rt + h / rt) := by
      calc ‖dΦ τs (τ's - e_θ θt)‖
          ≤ ‖dΦ τs‖ * ‖τ's - e_θ θt‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K₁ * (2 * Δ / rt + h / rt) :=
            mul_le_mul (hK₁ τs (hτ_disk s hs)) hτ'_diff (norm_nonneg _) hK₁_nonneg
    exact (norm_add_le _ _).trans (add_le_add hb1 hb2)
  intro s₁ hs₁ s₂ hs₂
  have hmvt := (convex_Icc (-h) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hE_deriv s hs).hasDerivWithinAt) hE'_bound hs₂ hs₁
  simpa [E, Real.norm_eq_abs] using hmvt

/-! ## Theorem 2: Concentric-Coil Spiral Theorem (Case B) -/

set_option maxHeartbeats 400000 in
/-- **Theorem 4.1 (Concentric-Coil Spiral Theorem, Case B / Boss #2)**:
Let `Φ` be a `C²` diffeomorphism near `0` with `Φ(0) = 0` and `dΦ₀ = I`, let `σ(θ) = g(θ) e_r(θ)`
be a convex decreasing spiral arm with `Δ(r) / r³ → 0` as `r → 0⁺`, and suppose there is a
reference non-degenerate square `Q₀` (none of whose vertices is `0`) such that
`|det L(r)| ≥ c₁ r` for small `r > 0`.
Then for every `ε > 0`, `Φ(σ)` contains a non-degenerate inscribed square of `ℓ^∞`-side length
in `(0, ε)`. -/
theorem theorem_boss2_spiral_caseB
    {Φ : Pt → Pt} {dΦ : Pt → (Pt →L[ℝ] Pt)} {Φ_inv : Pt → Pt}
    {R_dom K₁ K₂ : ℝ} (hR_dom : 0 < R_dom) (hK₁_nonneg : 0 ≤ K₁) (hK₂_nonneg : 0 ≤ K₂)
    (hΦ_inv_right : ∀ p ∈ disk R_dom, Φ (Φ_inv p) = p)
    (hΦ_inv_zero : Φ_inv 0 = 0)
    (hΦ_inv_deriv : HasFDerivAt Φ_inv (ContinuousLinearMap.id ℝ Pt) 0)
    (hΦ : ∀ p, HasFDerivAt Φ (dΦ p) p)
    (hK₁ : ∀ p ∈ disk R_dom, ‖dΦ p‖ ≤ K₁)
    (hK₂ : ∀ p ∈ disk R_dom, ∀ q ∈ disk R_dom, ‖dΦ p - dΦ q‖ ≤ K₂ * ‖p - q‖)
    {g g' : ℝ → ℝ} {θ₀ : ℝ}
    (hg_deriv : ∀ θ ≥ θ₀, HasDerivAt g (g' θ) θ)
    (hg_pos : ∀ θ ≥ θ₀, 0 < g θ)
    (hg_anti : StrictAntiOn g (Set.Ici θ₀))
    (hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0))
    (hg'_anti : AntitoneOn (fun θ => |g' θ|) (Set.Ici θ₀))
    (hgap : Filter.Tendsto (fun r => coilGap g g' θ₀ r / r ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (Q₀ : Quad) (hQ₀_sq : F Q₀ = 0) (hQ₀_nd : Q₀ 0 ≠ Q₀ 1) (hQ₀_nz : ∀ k, Q₀ k ≠ 0)
    {c₁ r₁ : ℝ} (hc₁ : 0 < c₁) (hr₁ : 0 < r₁)
    (hdet : ∀ r ∈ Set.Ioo 0 r₁,
      c₁ * r ≤ |(squareMatrix (fun k =>
        dΦ (Φ_inv (r • Q₀ k)) (e_θ (argPt (Φ_inv (r • Q₀ k)))))).det|) :
    ∀ ε > 0, ∃ θ : Fin 4 → ℝ, (∀ k, θ₀ ≤ θ k) ∧
      let Q : Quad := fun k => Φ (g (θ k) • e_r (θ k))
      F Q = 0 ∧ 0 < ‖Q 1 - Q 0‖ ∧ ‖Q 1 - Q 0‖ < ε := by
  intro ε hε
  -- Reference square radii and side length.
  let r0_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 4 => euclNorm (Q₀ k))
  let r0_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 4 => euclNorm (Q₀ k))
  have hr0_min_pos : 0 < r0_min := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact euclNorm_pos_of_ne_zero (hQ₀_nz k)
  have hr0_max_pos : 0 < r0_max :=
    lt_of_lt_of_le hr0_min_pos
      ((Finset.inf'_le (fun j : Fin 4 => euclNorm (Q₀ j)) (Finset.mem_univ (0 : Fin 4))).trans
        (Finset.le_sup' (fun j : Fin 4 => euclNorm (Q₀ j)) (Finset.mem_univ (0 : Fin 4))))
  have hQ0_rad : ∀ k : Fin 4, r0_min ≤ euclNorm (Q₀ k) ∧ euclNorm (Q₀ k) ≤ r0_max := fun k =>
    ⟨Finset.inf'_le (fun j : Fin 4 => euclNorm (Q₀ j)) (Finset.mem_univ k),
     Finset.le_sup' (fun j : Fin 4 => euclNorm (Q₀ j)) (Finset.mem_univ k)⟩
  set s0 : ℝ := ‖Q₀ 1 - Q₀ 0‖
  have hs0_pos : 0 < s0 := norm_pos_iff.2 (sub_ne_zero.2 hQ₀_nd.symm)
  -- From `HasFDerivAt Φ_inv id 0` and `Φ_inv 0 = 0`, extract `δ_inv > 0` such that
  -- `‖p‖ < δ_inv → ‖Φ_inv p - p‖ ≤ (r0_min / (4 * r0_max)) * ‖p‖`!
  -- Actually simpler: `‖Φ_inv p - p‖ ≤ (1 / 4) * euclNorm p`? Wait: `‖p‖ ≤ euclNorm p ≤ 2 * ‖p‖`,
  -- so `‖Φ_inv p - p‖ ≤ (1 / 4) * ‖p‖` implies `euclNorm (Φ_inv p - p) ≤ (1 / 2) * ‖p‖ ≤ (1 / 2) * euclNorm p`!!
  have hlittle := hΦ_inv_deriv.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlittle
  have hev_inv := hlittle (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [Metric.eventually_nhds_iff] at hev_inv
  obtain ⟨δ_inv, hδ_inv_pos, hδ_inv⟩ := hev_inv
  -- Constants for Cramer's rule and Lipschitz bound (kept opaque to avoid unfolding nested `min`s).
  obtain ⟨C₁, hC₁_pos, hC₁_ge⟩ : ∃ C₁ : ℝ, 0 < C₁ ∧ 192 * K₁ ^ 3 / c₁ ≤ C₁ :=
    ⟨192 * K₁ ^ 3 / c₁ + 1, by positivity, by linarith⟩
  obtain ⟨K', hK'_pos, hK'_ge⟩ : ∃ K' : ℝ, 0 < K' ∧ K₂ + K₁ * (3 / (r0_min / 2)) ≤ K' := by
    refine ⟨K₂ + K₁ * (3 / (r0_min / 2)) + 1, by positivity, by linarith⟩
  -- Threshold from `coilGap / r^3 → 0`: choose `target > 0` small enough.
  obtain ⟨target, htarget_pos, ht_rad, ht_contr, ht_side, ht_Rdom⟩ :
      ∃ target : ℝ, 0 < target ∧
        target ≤ 1 / (64 * C₁ * (K₁ + 1) * (2 * r0_max) ^ 3 * (16 * C₁ * K')) ∧
        target ≤ 1 / (16 * C₁ * K' * (2 * r0_max) ^ 3) ∧
        target ≤ s0 / (32 * (K₁ + 1) * (16 * C₁ * (K₁ + 1) + 1) * (2 * r0_max) ^ 3) ∧
        target ≤ R_dom / (4 * (2 * r0_max) ^ 3) := by
    refine ⟨min (min (1 / (64 * C₁ * (K₁ + 1) * (2 * r0_max) ^ 3 * (16 * C₁ * K')))
                     (1 / (16 * C₁ * K' * (2 * r0_max) ^ 3)))
                (min (s0 / (32 * (K₁ + 1) * (16 * C₁ * (K₁ + 1) + 1) * (2 * r0_max) ^ 3))
                     (R_dom / (4 * (2 * r0_max) ^ 3))),
      by positivity,
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _),
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hev_gap := (Metric.tendsto_nhdsWithin_nhds.1 hgap) target htarget_pos
  obtain ⟨δ_gap, hδ_gap_pos, hδ_gap⟩ := hev_gap
  -- Pick a single sufficiently small `r > 0` satisfying all constraints (kept opaque).
  have hg_hi_pos : 0 < g (θ₀ + 4 * Real.pi) := hg_pos (θ₀ + 4 * Real.pi) (by linarith [Real.pi_pos])
  obtain ⟨r, hr_pos, hr_lt_r1, hr_Rdom, hr_inv, hr_gap, hr_g, hr_ε, hr_h, hr_half⟩ :
      ∃ r : ℝ, 0 < r ∧ r < r₁ ∧
        r ≤ R_dom / (4 * r0_max) ∧
        r ≤ δ_inv / (2 * r0_max) ∧
        r ≤ δ_gap / (4 * r0_max) ∧
        r ≤ g (θ₀ + 4 * Real.pi) / (4 * r0_max) ∧
        r ≤ ε / (2 * s0) ∧
        r ≤ 4 * C₁ * K' * r0_min ∧
        r ≤ 1 / 2 := by
    refine ⟨min
      (min (min (r₁ / 2) (R_dom / (4 * r0_max)))
           (min (δ_inv / (2 * r0_max)) (δ_gap / (4 * r0_max))))
      (min (min (g (θ₀ + 4 * Real.pi) / (4 * r0_max)) (ε / (2 * s0)))
           (min (4 * C₁ * K' * r0_min) (1 / 2))),
      by positivity,
      lt_of_le_of_lt (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
        (by linarith),
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)),
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  -- Set up `P_k = r • Q₀ k`, `w_k = Φ_inv (P_k)`, `rt_k = euclNorm w_k`, `θt_k = argPt w_k`, `u_k`.
  let P : Quad := fun k => r • Q₀ k
  let w : Quad := fun k => Φ_inv (P k)
  let rt : Fin 4 → ℝ := fun k => euclNorm (w k)
  let θt : Fin 4 → ℝ := fun k => argPt (w k)
  let u : Quad := fun k => dΦ (w k) (e_θ (θt k))
  -- Bounds on `P k` and `w k`.
  have hP_disk : ∀ k, P k ∈ disk R_dom := by
    intro k
    rw [mem_disk_iff_euclNorm (le_of_lt hR_dom)]
    rw [euclNorm_smul (le_of_lt hr_pos)]
    have h1 : r * euclNorm (Q₀ k) ≤ r * r0_max :=
      mul_le_mul_of_nonneg_left (hQ0_rad k).2 (le_of_lt hr_pos)
    have h2 : r * r0_max ≤ R_dom / 4 := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * r0_max)).1 hr_Rdom
      linarith
    linarith
  have hw_approx : ∀ k, ‖w k - P k‖ ≤ (1 / 4 : ℝ) * ‖P k‖ := by
    intro k
    have hPk_lt : dist (P k) 0 < δ_inv := by
      rw [dist_zero_right]
      calc ‖P k‖ ≤ euclNorm (P k) := norm_le_euclNorm _
        _ = r * euclNorm (Q₀ k) := euclNorm_smul (le_of_lt hr_pos) _
        _ ≤ r * r0_max := mul_le_mul_of_nonneg_left (hQ0_rad k).2 (le_of_lt hr_pos)
        _ ≤ δ_inv / 2 := by
            have := (le_div_iff₀ (by positivity : 0 < 2 * r0_max)).1 hr_inv
            linarith
        _ < δ_inv := by linarith
    have h := hδ_inv hPk_lt
    simpa [w, hΦ_inv_zero, ContinuousLinearMap.id_apply] using h
  have hrt_bounds : ∀ k, (r0_min / 2) * r ≤ rt k ∧ rt k ≤ (2 * r0_max) * r := by
    intro k
    have htri : ∀ a b : Pt, euclNorm (a + b) ≤ euclNorm a + euclNorm b := by
      intro a b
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
    have hdiff_eucl : euclNorm (w k - P k) ≤ (1 / 2 : ℝ) * euclNorm (P k) := by
      calc euclNorm (w k - P k) ≤ 2 * ‖w k - P k‖ := euclNorm_le_two_mul_norm _
        _ ≤ 2 * ((1 / 4 : ℝ) * ‖P k‖) := by linarith [hw_approx k]
        _ = (1 / 2 : ℝ) * ‖P k‖ := by ring
        _ ≤ (1 / 2 : ℝ) * euclNorm (P k) := by linarith [norm_le_euclNorm (P k)]
    have hP_eucl : euclNorm (P k) = r * euclNorm (Q₀ k) := euclNorm_smul (le_of_lt hr_pos) _
    have hlo1 : euclNorm (P k) ≤ euclNorm (w k) + euclNorm (P k - w k) := by
      simpa [add_sub_cancel] using htri (w k) (P k - w k)
    have hsym : euclNorm (P k - w k) = euclNorm (w k - P k) := by
      unfold euclNorm; simp only [Prod.fst_sub, Prod.snd_sub]; ring_nf
    have hhi1 : euclNorm (w k) ≤ euclNorm (P k) + euclNorm (w k - P k) := by
      simpa [add_sub_cancel] using htri (P k) (w k - P k)
    constructor
    · have : (1 / 2 : ℝ) * (r * euclNorm (Q₀ k)) ≤ rt k := by
        dsimp [rt]; linarith [hlo1, hsym, hdiff_eucl, hP_eucl]
      have : (r0_min / 2) * r ≤ (1 / 2 : ℝ) * (r * euclNorm (Q₀ k)) := by
        have := mul_le_mul_of_nonneg_left (hQ0_rad k).1 (le_of_lt hr_pos)
        linarith
      linarith
    · have : rt k ≤ (3 / 2 : ℝ) * (r * euclNorm (Q₀ k)) := by
        dsimp [rt]; linarith [hhi1, hdiff_eucl, hP_eucl]
      have : (3 / 2 : ℝ) * (r * euclNorm (Q₀ k)) ≤ (2 * r0_max) * r := by
        have := mul_le_mul_of_nonneg_left (hQ0_rad k).2 (le_of_lt hr_pos)
        nlinarith [euclNorm_nonneg (Q₀ k)]
      linarith
  have hw_nz : ∀ k, w k ≠ 0 := by
    intro k hw0
    have hpos : 0 < rt k := lt_of_lt_of_le (by positivity) (hrt_bounds k).1
    have hzero : rt k = 0 := by simp [rt, hw0, euclNorm]
    linarith
  have hw_disk : ∀ k, w k ∈ disk R_dom := by
    intro k
    rw [mem_disk_iff_euclNorm (le_of_lt hR_dom)]
    have h1 := (hrt_bounds k).2
    have h2 : (2 * r0_max) * r ≤ R_dom / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * r0_max)).1 hr_Rdom
      linarith
    linarith
  -- Bound on `coilGap g g' θ₀ (rt k)`.
  let Δ_k : Fin 4 → ℝ := fun k => coilGap g g' θ₀ (rt k)
  let Δ_max : ℝ := target * (2 * r0_max) ^ 3 * r ^ 3
  have hΔ_le : ∀ k, Δ_k k ≤ Δ_max := by
    intro k
    have hrt_pos_k : 0 < rt k := lt_of_lt_of_le (by positivity) (hrt_bounds k).1
    have hrt_lt_gap : dist (rt k) 0 < δ_gap := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hrt_pos_k]
      have h1 := (hrt_bounds k).2
      have h2 : (2 * r0_max) * r ≤ δ_gap / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 4 * r0_max)).1 hr_gap
        linarith
      linarith
    have hlt := hδ_gap hrt_pos_k hrt_lt_gap
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (coilGap_nonneg _ _ _ _) (by positivity))] at hlt
    have h1 : Δ_k k ≤ target * (rt k) ^ 3 :=
      (div_le_iff₀ (pow_pos hrt_pos_k 3)).1 (le_of_lt hlt)
    have h2 : (rt k) ^ 3 ≤ ((2 * r0_max) * r) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt hrt_pos_k) (hrt_bounds k).2 3
    calc Δ_k k ≤ target * (rt k) ^ 3 := h1
      _ ≤ target * ((2 * r0_max) * r) ^ 3 := mul_le_mul_of_nonneg_left h2 (le_of_lt htarget_pos)
      _ = Δ_max := by ring
  -- Pick the 4 coil points `θStar k`.
  have hcoils : ∀ k : Fin 4,
      ∃ (θStar : ℝ) (m : ℤ),
        θStar = θt k + (m : ℝ) * (2 * Real.pi) ∧
        θ₀ + 2 * Real.pi ≤ θStar ∧
        ∀ δ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          θ₀ ≤ θStar + δ ∧
          |g (θStar + δ) - rt k| ≤ Δ_k k ∧
          |g' (θStar + δ)| ≤ Δ_k k := by
    intro k
    have hrt_pos_k : 0 < rt k := lt_of_lt_of_le (by positivity) (hrt_bounds k).1
    have hrt_lt_g : rt k < g (θ₀ + 4 * Real.pi) := by
      have h1 := (hrt_bounds k).2
      have h2 : (2 * r0_max) * r ≤ g (θ₀ + 4 * Real.pi) / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 4 * r0_max)).1 hr_g
        linarith
      linarith
    exact exists_coil_point hg_deriv hg_anti hg_tendsto hg'_anti hrt_pos_k hrt_lt_g (θt k)
  choose θStar mInt hmInt hθStar_ge hcoil_prop using hcoils
  -- Fix contraction box half-width `h := r^2 / (16 * C₁ * K')`.
  set h : ℝ := r ^ 2 / (16 * C₁ * K')
  have hh_pos : 0 < h := by positivity
  have hh_le_rt : ∀ k, h ≤ rt k / 2 := by
    intro k
    have h1 : h ≤ (r0_min / 2) * r / 2 := by
      have : r ^ 2 ≤ r * (4 * C₁ * K' * r0_min) := by
        simpa [sq] using mul_le_mul_of_nonneg_left hr_h (le_of_lt hr_pos)
      rw [div_le_iff₀ (by positivity : 0 < 16 * C₁ * K')]
      linarith
    linarith [(hrt_bounds k).1]
  have hR_sum : ∀ k, rt k + Δ_max ≤ R_dom := by
    intro k
    have h1 : rt k ≤ R_dom / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * r0_max)).1 hr_Rdom
      linarith [(hrt_bounds k).2]
    have h2 : Δ_max ≤ R_dom / 4 := by
      have hr3 : r ^ 3 ≤ 1 := by
        have : r ≤ 1 := by linarith
        exact pow_le_one₀ (le_of_lt hr_pos) this
      have ht2 : target * (2 * r0_max) ^ 3 ≤ R_dom / 4 := by
        have := (le_div_iff₀ (by positivity : 0 < 4 * (2 * r0_max) ^ 3)).1 ht_Rdom
        linarith
      calc Δ_max = (target * (2 * r0_max) ^ 3) * r ^ 3 := by ring
        _ ≤ (R_dom / 4) * 1 := mul_le_mul ht2 hr3 (by positivity) (by positivity)
        _ = R_dom / 4 := mul_one _
    linarith
  -- Define the 4 spiral arcs `Ck k s` and verify error/Lipschitz bounds.
  let Ck : Fin 4 → ℝ → Pt := fun k s => Φ (g (θStar k + s / rt k) • e_r (θt k + s / rt k))
  have hPhi_w : ∀ k, Φ (w k) = P k := fun k => hΦ_inv_right (P k) (hP_disk k)
  have hw_polar : ∀ k, rt k • e_r (θt k) = w k := fun k => polar_repr (hw_nz k)
  have hCk_arc : ∀ k : Fin 4,
      ‖Ck k 0 - P k‖ ≤ K₁ * Δ_max ∧
      ∀ s₁ ∈ Set.Icc (-h) h, ∀ s₂ ∈ Set.Icc (-h) h,
        ‖(Ck k s₁ - P k - s₁ • u k) - (Ck k s₂ - P k - s₂ • u k)‖ ≤
          (K' * (Δ_max / r + h / r)) * |s₁ - s₂| := by
    intro k
    have hrt_pos_k : 0 < rt k := lt_of_lt_of_le (by positivity) (hrt_bounds k).1
    have hcoil_max : ∀ δ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        θ₀ ≤ θStar k + δ ∧ |g (θStar k + δ) - rt k| ≤ Δ_max ∧ |g' (θStar k + δ)| ≤ Δ_max := by
      intro δ hδ
      have hc := hcoil_prop k δ hδ
      exact ⟨hc.1, hc.2.1.trans (hΔ_le k), hc.2.2.trans (hΔ_le k)⟩
    have harc := spiral_arc_error_and_lipschitz (θt := θt k) hK₁_nonneg hK₂_nonneg hΦ hK₁ hK₂
      hg_deriv hg_pos hrt_pos_k (by positivity : 0 ≤ Δ_max) (le_of_lt hh_pos) (hh_le_rt k)
      (hR_sum k) hcoil_max
    dsimp only at harc
    rw [hw_polar k, hPhi_w k] at harc
    refine ⟨harc.1, fun s₁ hs₁ s₂ hs₂ => ?_⟩
    have hlip := harc.2 s₁ hs₁ s₂ hs₂
    have hconst : K₂ * (Δ_max + h) + K₁ * (2 * Δ_max / rt k + h / rt k) ≤
        K' * (Δ_max / r + h / r) := by
      have hr_le_1 : r ≤ 1 := by linarith
      have h1 : Δ_max + h ≤ (Δ_max / r + h / r) := by
        have hmul : (Δ_max + h) * r ≤ (Δ_max + h) * 1 :=
          mul_le_mul_of_nonneg_left hr_le_1 (by positivity)
        have hdiv : Δ_max + h ≤ (Δ_max + h) / r := (le_div_iff₀ hr_pos).2 (by linarith)
        simpa [add_div] using hdiv
      have hrt_inv : (rt k)⁻¹ ≤ ((r0_min / 2) * r)⁻¹ :=
        inv_anti₀ (by positivity) (hrt_bounds k).1
      have h2 : 2 * Δ_max / rt k + h / rt k ≤ (3 / (r0_min / 2)) * (Δ_max / r + h / r) := by
        have ha : 2 * Δ_max / rt k ≤ (2 / (r0_min / 2)) * (Δ_max / r) := by
          rw [div_eq_mul_inv, show (2 / (r0_min / 2)) * (Δ_max / r) = (2 * Δ_max) * ((r0_min / 2) * r)⁻¹ by
            rw [mul_inv]; ring]
          exact mul_le_mul_of_nonneg_left hrt_inv (by positivity)
        have hb : h / rt k ≤ (1 / (r0_min / 2)) * (h / r) := by
          rw [div_eq_mul_inv, show (1 / (r0_min / 2)) * (h / r) = h * ((r0_min / 2) * r)⁻¹ by
            rw [mul_inv]; ring]
          exact mul_le_mul_of_nonneg_left hrt_inv (le_of_lt hh_pos)
        have h2a : (2 / (r0_min / 2)) * (Δ_max / r) ≤ (3 / (r0_min / 2)) * (Δ_max / r) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
        have h2b : (1 / (r0_min / 2)) * (h / r) ≤ (3 / (r0_min / 2)) * (h / r) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
        linarith
      calc K₂ * (Δ_max + h) + K₁ * (2 * Δ_max / rt k + h / rt k)
          ≤ K₂ * (Δ_max / r + h / r) + K₁ * ((3 / (r0_min / 2)) * (Δ_max / r + h / r)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hK₂_nonneg)
              (mul_le_mul_of_nonneg_left h2 hK₁_nonneg)
        _ = (K₂ + K₁ * (3 / (r0_min / 2))) * (Δ_max / r + h / r) := by ring
        _ ≤ K' * (Δ_max / r + h / r) := mul_le_mul_of_nonneg_right hK'_ge (by positivity)
    exact hlip.trans (mul_le_mul_of_nonneg_right hconst (abs_nonneg _))
  -- Invert `L_op u` via Cramer's rule: `‖L(u)⁻¹‖ ≤ C₁ / r`.
  have hdet_r : c₁ * r ≤ |(squareMatrix u).det| := hdet r ⟨hr_pos, hr_lt_r1⟩
  have hdet_nz : (squareMatrix u).det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet_r
    linarith [mul_pos hc₁ hr_pos]
  have hu_norm : ‖u‖ ≤ K₁ := by
    rw [pi_norm_le_iff_of_nonneg hK₁_nonneg]
    intro k
    calc ‖dΦ (w k) (e_θ (θt k))‖ ≤ ‖dΦ (w k)‖ * ‖e_θ (θt k)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K₁ * 1 := mul_le_mul (hK₁ (w k) (hw_disk k)) (norm_e_θ_le _) (norm_nonneg _) hK₁_nonneg
      _ = K₁ := mul_one _
  let L_equiv := L_op_equiv u hdet_nz
  have hCL : ‖(L_equiv.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C₁ / r := by
    have hcramer := norm_L_op_equiv_symm_le_cramer u hdet_nz hK₁_nonneg hu_norm
    calc ‖(L_equiv.symm : Vec4 →L[ℝ] Vec4)‖
        ≤ 192 * K₁ ^ 3 / |(squareMatrix u).det| := hcramer
      _ ≤ 192 * K₁ ^ 3 / (c₁ * r) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hc₁ hr_pos) hdet_r
      _ = (192 * K₁ ^ 3 / c₁) / r := by ring
      _ ≤ C₁ / r := div_le_div_of_nonneg_right hC₁_ge (le_of_lt hr_pos)
  -- Verify contraction & radius conditions for Lemma 2.1.
  set η : ℝ := K₁ * Δ_max
  set lam : ℝ := K' * (Δ_max / r + h / r)
  have hFP : F P = 0 := by
    have : P = r • Q₀ := rfl
    rw [this, map_smul, hQ₀_sq, smul_zero]
  have h_contr : 4 * (C₁ / r) * lam ≤ 1 / 2 := by
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have h1 : 4 * (C₁ / r) * (K' * (h / r)) = 1 / 4 := by
      have hhr : h / r = r / (16 * C₁ * K') := by
        dsimp [h]
        rw [div_div, show r ^ 2 = r * r by ring,
            show 16 * C₁ * K' * r = (16 * C₁ * K') * r by ring,
            mul_div_mul_right _ _ hr_ne]
      rw [hhr]
      have h16 : 4 * (C₁ / r) * (K' * (r / (16 * C₁ * K'))) =
          ((4 * C₁ * K') * r) / ((16 * C₁ * K') * r) := by ring
      rw [h16, mul_div_mul_right _ _ hr_ne]
      have hck_ne : C₁ * K' ≠ 0 := mul_ne_zero (ne_of_gt hC₁_pos) (ne_of_gt hK'_pos)
      calc (4 * C₁ * K') / (16 * C₁ * K')
          = (4 * (C₁ * K')) / (16 * (C₁ * K')) := by ring
        _ = 4 / 16 := mul_div_mul_right _ _ hck_ne
        _ = 1 / 4 := by norm_num
    have h2 : 4 * (C₁ / r) * (K' * (Δ_max / r)) ≤ 1 / 4 := by
      have ht_mul : target * (16 * C₁ * K' * (2 * r0_max) ^ 3) ≤ 1 :=
        (le_div_iff₀ (by positivity)).1 ht_contr
      have hdiv2 : (C₁ / r) * (r ^ 3 / r) = C₁ * r := by
        rw [show r ^ 3 = r ^ 2 * r by ring, mul_div_cancel_right₀ _ hr_ne,
            div_mul_eq_mul_div, show r ^ 2 = r * r by ring, ← mul_assoc,
            mul_div_cancel_right₀ _ hr_ne]
      have hsimp : 4 * (C₁ / r) * (K' * (Δ_max / r)) =
          (target * (16 * C₁ * K' * (2 * r0_max) ^ 3)) * r / 4 := by
        calc 4 * (C₁ / r) * (K' * ((target * (2 * r0_max) ^ 3 * r ^ 3) / r))
            = 4 * K' * target * (2 * r0_max) ^ 3 * ((C₁ / r) * (r ^ 3 / r)) := by ring
          _ = 4 * K' * target * (2 * r0_max) ^ 3 * (C₁ * r) := by rw [hdiv2]
          _ = (target * (16 * C₁ * K' * (2 * r0_max) ^ 3)) * r / 4 := by ring
      rw [hsimp]
      have hprod_le : (target * (16 * C₁ * K' * (2 * r0_max) ^ 3)) * r ≤ 1 * 1 :=
        mul_le_mul ht_mul (by linarith : r ≤ 1) (le_of_lt hr_pos) (by norm_num)
      linarith
    have hsum : 4 * (C₁ / r) * lam = 4 * (C₁ / r) * (K' * (Δ_max / r)) + 4 * (C₁ / r) * (K' * (h / r)) := by
      dsimp [lam]; ring
    linarith
  have h_rad : 8 * (C₁ / r) * η ≤ h := by
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have ht_mul : target * (64 * C₁ * (K₁ + 1) * (2 * r0_max) ^ 3 * (16 * C₁ * K')) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 ht_rad
    have hdiv : (C₁ / r) * r ^ 3 = C₁ * r ^ 2 := by
      rw [div_mul_eq_mul_div, show r ^ 3 = r ^ 2 * r by ring, ← mul_assoc,
          mul_div_cancel_right₀ _ hr_ne]
    have hlhs : 8 * (C₁ / r) * η = 8 * C₁ * K₁ * target * (2 * r0_max) ^ 3 * r ^ 2 := by
      calc 8 * (C₁ / r) * (K₁ * (target * (2 * r0_max) ^ 3 * r ^ 3))
          = 8 * K₁ * target * (2 * r0_max) ^ 3 * ((C₁ / r) * r ^ 3) := by ring
        _ = 8 * K₁ * target * (2 * r0_max) ^ 3 * (C₁ * r ^ 2) := by rw [hdiv]
        _ = 8 * C₁ * K₁ * target * (2 * r0_max) ^ 3 * r ^ 2 := by ring
    rw [hlhs]
    dsimp [h]
    rw [le_div_iff₀ (by positivity : 0 < 16 * C₁ * K')]
    have hcoeff : 8 * C₁ * K₁ * target * (2 * r0_max) ^ 3 * (16 * C₁ * K') ≤ 1 := by
      have hpos : 0 ≤ C₁ * target * (2 * r0_max) ^ 3 * (16 * C₁ * K') := by positivity
      have hstep : 8 * K₁ ≤ 64 * (K₁ + 1) := by linarith
      have hle := mul_le_mul_of_nonneg_right hstep hpos
      have hl : 8 * K₁ * (C₁ * target * (2 * r0_max) ^ 3 * (16 * C₁ * K')) =
          8 * C₁ * K₁ * target * (2 * r0_max) ^ 3 * (16 * C₁ * K') := by ring
      have hr : 64 * (K₁ + 1) * (C₁ * target * (2 * r0_max) ^ 3 * (16 * C₁ * K')) =
          target * (64 * C₁ * (K₁ + 1) * (2 * r0_max) ^ 3 * (16 * C₁ * K')) := by ring
      linarith
    calc 8 * C₁ * K₁ * target * (2 * r0_max) ^ 3 * r ^ 2 * (16 * C₁ * K')
        = (8 * C₁ * K₁ * target * (2 * r0_max) ^ 3 * (16 * C₁ * K')) * r ^ 2 := by ring
      _ ≤ 1 * r ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg r)
      _ = r ^ 2 := one_mul _
  -- Apply Lemma 2.1 (`lemma_transverse_contraction`)!
  obtain ⟨sStar, hs_norm, hF_sol, _⟩ := lemma_transverse_contraction
    P u hFP L_equiv (L_op_equiv_toCLM u hdet_nz)
    (C_L := C₁ / r) (h := h) (η := η) (lam := lam)
    (by positivity) hCL (by positivity) (by positivity) Ck
    (fun k => (hCk_arc k).1) (fun k => (hCk_arc k).2) h_contr h_rad
  -- Recover angles `θ_sol k := θStar k + sStar k / rt k ≥ θ₀` on the spiral arm.
  let θ_sol : Fin 4 → ℝ := fun k => θStar k + sStar k / rt k
  have hs_le_h : ∀ k, |sStar k| ≤ h := by
    intro k
    have h1 := (norm_vec4_le_iff (by positivity : 0 ≤ 8 * (C₁ / r) * η)).1 hs_norm k
    exact h1.trans h_rad
  have hθ_ge : ∀ k, θ₀ ≤ θ_sol k := by
    intro k
    have hδ : sStar k / rt k ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      have hrt_pos_k : 0 < rt k := lt_of_lt_of_le (by positivity) (hrt_bounds k).1
      have habs : |sStar k / rt k| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hrt_pos_k, div_le_iff₀ hrt_pos_k]
        linarith [hs_le_h k, hh_le_rt k]
      exact abs_le.1 habs
    exact (hcoil_prop k _ hδ).1
  have hQ_eq : (fun k => Φ (g (θ_sol k) • e_r (θ_sol k))) = (fun k => Ck k (sStar k)) := by
    funext k
    have her_eq : e_r (θ_sol k) = e_r (θt k + sStar k / rt k) := by
      have harg : θ_sol k = (θt k + sStar k / rt k) + (mInt k : ℝ) * (2 * Real.pi) := by
        dsimp [θ_sol]
        rw [hmInt k]
        ring
      rw [harg]
      apply Prod.ext
      · exact Real.cos_add_int_mul_two_pi _ _
      · exact Real.sin_add_int_mul_two_pi _ _
    dsimp only [Ck]
    rw [her_eq]
  -- Non-degeneracy and `< ε` side-length bound!
  let Q_sol : Quad := fun k => Φ (g (θ_sol k) • e_r (θ_sol k))
  have hshift_k : ∀ k, ‖Q_sol k - P k‖ ≤ (r * s0) / 4 := by
    intro k
    have hQk : Q_sol k = Ck k (sStar k) := congrFun hQ_eq k
    rw [hQk]
    have hsplit : Ck k (sStar k) - P k =
        sStar k • u k + ((Ck k (sStar k) - P k - sStar k • u k) -
          (Ck k 0 - P k - (0 : ℝ) • u k)) + (Ck k 0 - P k) := by
      simp only [zero_smul, sub_zero]; abel
    rw [hsplit]
    have hsk_ρ : |sStar k| ≤ 8 * (C₁ / r) * η :=
      (norm_vec4_le_iff (by positivity : 0 ≤ 8 * (C₁ / r) * η)).1 hs_norm k
    have hu_k : ‖u k‖ ≤ K₁ := (norm_le_pi_norm u k).trans hu_norm
    have h1 : ‖sStar k • u k‖ ≤ K₁ * (8 * (C₁ / r) * η) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |sStar k| * ‖u k‖ ≤ (8 * (C₁ / r) * η) * K₁ :=
            mul_le_mul hsk_ρ hu_k (norm_nonneg _) (by positivity)
        _ = K₁ * (8 * (C₁ / r) * η) := mul_comm _ _
    have h2 : ‖(Ck k (sStar k) - P k - sStar k • u k) - (Ck k 0 - P k - (0 : ℝ) • u k)‖ ≤
        lam * (8 * (C₁ / r) * η) := by
      have hs_mem : sStar k ∈ Set.Icc (-h) h := abs_le.1 (hs_le_h k)
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-h) h := ⟨by linarith [hh_pos], by linarith [hh_pos]⟩
      have hlip := (hCk_arc k).2 (sStar k) hs_mem 0 h0_mem
      rw [sub_zero] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hsk_ρ (by positivity))
    have h3 : ‖Ck k 0 - P k‖ ≤ η := (hCk_arc k).1
    have h2_simp : lam * (8 * (C₁ / r) * η) ≤ η := by
      calc lam * (8 * (C₁ / r) * η)
          = (4 * (C₁ / r) * lam) * (2 * η) := by ring
        _ ≤ (1 / 2 : ℝ) * (2 * η) := mul_le_mul_of_nonneg_right h_contr (by positivity)
        _ = η := by ring
    have htot : ‖sStar k • u k + ((Ck k (sStar k) - P k - sStar k • u k) -
          (Ck k 0 - P k - (0 : ℝ) • u k)) + (Ck k 0 - P k)‖ ≤
        (8 * C₁ * K₁ / r + 2) * η := by
      set w1 := sStar k • u k
      set w2 := (Ck k (sStar k) - P k - sStar k • u k) - (Ck k 0 - P k - (0 : ℝ) • u k)
      set w3 := Ck k 0 - P k
      have htri : ‖w1 + w2 + w3‖ ≤ ‖w1‖ + ‖w2‖ + ‖w3‖ :=
        (norm_add_le (w1 + w2) w3).trans (add_le_add (norm_add_le w1 w2) le_rfl)
      have hsum : ‖w1‖ + ‖w2‖ + ‖w3‖ ≤ (8 * C₁ * K₁ / r + 2) * η := by
        have h123 : ‖w1‖ + ‖w2‖ + ‖w3‖ ≤ K₁ * (8 * (C₁ / r) * η) + η + η :=
          add_le_add (add_le_add h1 (h2.trans h2_simp)) h3
        have heq : K₁ * (8 * (C₁ / r) * η) + η + η = (8 * C₁ * K₁ / r + 2) * η := by ring
        exact h123.trans_eq heq
      exact htri.trans hsum
    refine htot.trans ?_
    -- Show `(8 * C₁ * K₁ / r + 2) * η ≤ r * s0 / 4`.
    have ht_mul : target * (32 * (K₁ + 1) * (16 * C₁ * (K₁ + 1) + 1) * (2 * r0_max) ^ 3) ≤ s0 :=
      (le_div_iff₀ (by positivity)).1 ht_side
    have h_rew : (8 * C₁ * K₁ / r + 2) * η =
        (8 * C₁ * K₁ + 2 * r) * K₁ * target * (2 * r0_max) ^ 3 * r ^ 2 := by
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hdiv3 : (8 * C₁ * K₁ / r + 2) * r ^ 3 = (8 * C₁ * K₁ + 2 * r) * r ^ 2 := by
        rw [add_mul, div_mul_eq_mul_div, show r ^ 3 = r ^ 2 * r by ring, ← mul_assoc,
            mul_div_cancel_right₀ _ hr_ne]
        ring
      calc (8 * C₁ * K₁ / r + 2) * (K₁ * (target * (2 * r0_max) ^ 3 * r ^ 3))
          = ((8 * C₁ * K₁ / r + 2) * r ^ 3) * (K₁ * target * (2 * r0_max) ^ 3) := by ring
        _ = ((8 * C₁ * K₁ + 2 * r) * r ^ 2) * (K₁ * target * (2 * r0_max) ^ 3) := by rw [hdiv3]
        _ = (8 * C₁ * K₁ + 2 * r) * K₁ * target * (2 * r0_max) ^ 3 * r ^ 2 := by ring
    rw [h_rew]
    have hcoef : (8 * C₁ * K₁ + 2 * r) * K₁ * target * (2 * r0_max) ^ 3 ≤ s0 / 4 := by
      have h1 : (8 * C₁ * K₁ + 2 * r) * K₁ ≤ 8 * (K₁ + 1) * (16 * C₁ * (K₁ + 1) + 1) := by
        have h1a : 8 * C₁ * K₁ + 2 * r ≤ 16 * C₁ * (K₁ + 1) + 1 := by
          have h2r : 2 * r ≤ 1 := by linarith [hr_half]
          have h8 : 8 * C₁ * K₁ ≤ 16 * C₁ * (K₁ + 1) := by
            have : 0 ≤ C₁ * K₁ := mul_nonneg (le_of_lt hC₁_pos) hK₁_nonneg
            linarith [hC₁_pos]
          linarith
        have h1b : K₁ ≤ 8 * (K₁ + 1) := by linarith [hK₁_nonneg]
        calc (8 * C₁ * K₁ + 2 * r) * K₁
            ≤ (16 * C₁ * (K₁ + 1) + 1) * (8 * (K₁ + 1)) :=
              mul_le_mul h1a h1b hK₁_nonneg (by positivity)
          _ = 8 * (K₁ + 1) * (16 * C₁ * (K₁ + 1) + 1) := by ring
      have hpos : 0 ≤ target * (2 * r0_max) ^ 3 := by positivity
      calc (8 * C₁ * K₁ + 2 * r) * K₁ * target * (2 * r0_max) ^ 3
          = ((8 * C₁ * K₁ + 2 * r) * K₁) * (target * (2 * r0_max) ^ 3) := by ring
        _ ≤ (8 * (K₁ + 1) * (16 * C₁ * (K₁ + 1) + 1)) * (target * (2 * r0_max) ^ 3) :=
            mul_le_mul_of_nonneg_right h1 hpos
        _ = (target * (32 * (K₁ + 1) * (16 * C₁ * (K₁ + 1) + 1) * (2 * r0_max) ^ 3)) / 4 := by ring
        _ ≤ s0 / 4 := div_le_div_of_nonneg_right ht_mul (by norm_num)
    have hr2_le : r ^ 2 ≤ r := by
      calc r ^ 2 = r * r := sq r
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left (by linarith [hr_half]) (le_of_lt hr_pos)
        _ = r := mul_one r
    calc (8 * C₁ * K₁ + 2 * r) * K₁ * target * (2 * r0_max) ^ 3 * r ^ 2
        ≤ (s0 / 4) * r := mul_le_mul hcoef hr2_le (sq_nonneg r) (by positivity)
      _ = r * s0 / 4 := by ring
  have hP_side : ‖P 1 - P 0‖ = r * s0 := by
    have : P 1 - P 0 = r • (Q₀ 1 - Q₀ 0) := by simp [P, smul_sub]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hside_lo : 0 < ‖Q_sol 1 - Q_sol 0‖ := by
    have htri : ‖P 1 - P 0‖ ≤ ‖Q_sol 1 - Q_sol 0‖ + ‖Q_sol 1 - P 1‖ + ‖Q_sol 0 - P 0‖ := by
      have hid : P 1 - P 0 = (Q_sol 1 - Q_sol 0) - (Q_sol 1 - P 1) + (Q_sol 0 - P 0) := by abel
      rw [hid]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h0 := hshift_k 0
    have h1 := hshift_k 1
    linarith only [htri, hP_side, h0, h1, mul_pos hr_pos hs0_pos]
  have hside_hi : ‖Q_sol 1 - Q_sol 0‖ < ε := by
    have htri : ‖Q_sol 1 - Q_sol 0‖ ≤ ‖P 1 - P 0‖ + ‖Q_sol 1 - P 1‖ + ‖Q_sol 0 - P 0‖ := by
      have hid : Q_sol 1 - Q_sol 0 = (P 1 - P 0) + (Q_sol 1 - P 1) - (Q_sol 0 - P 0) := by abel
      rw [hid]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h0 := hshift_k 0
    have h1 := hshift_k 1
    have hrε : r * s0 ≤ ε / 2 := by
      have h1' : r * (2 * s0) ≤ ε := (le_div_iff₀ (by positivity : 0 < 2 * s0)).1 hr_ε
      have h2' : r * (2 * s0) = 2 * (r * s0) := by ring
      linarith only [h1', h2']
    linarith only [htri, hP_side, h0, h1, hrε, hε]
  refine ⟨θ_sol, hθ_ge, ?_, hside_lo, hside_hi⟩
  change F Q_sol = 0
  dsimp [Q_sol]
  rw [hQ_eq]
  exact hF_sol

/-- Infinite-set corollary of Theorem 2: any warped spiral satisfying the Case B hypotheses
contains infinitely many pairwise distinct non-degenerate inscribed squares. -/
theorem theorem_boss2_infinite_squares
    {Φ : Pt → Pt} {dΦ : Pt → (Pt →L[ℝ] Pt)} {Φ_inv : Pt → Pt}
    {R_dom K₁ K₂ : ℝ} (hR_dom : 0 < R_dom) (hK₁_nonneg : 0 ≤ K₁) (hK₂_nonneg : 0 ≤ K₂)
    (hΦ_inv_right : ∀ p ∈ disk R_dom, Φ (Φ_inv p) = p)
    (hΦ_inv_zero : Φ_inv 0 = 0)
    (hΦ_inv_deriv : HasFDerivAt Φ_inv (ContinuousLinearMap.id ℝ Pt) 0)
    (hΦ : ∀ p, HasFDerivAt Φ (dΦ p) p)
    (hK₁ : ∀ p ∈ disk R_dom, ‖dΦ p‖ ≤ K₁)
    (hK₂ : ∀ p ∈ disk R_dom, ∀ q ∈ disk R_dom, ‖dΦ p - dΦ q‖ ≤ K₂ * ‖p - q‖)
    {g g' : ℝ → ℝ} {θ₀ : ℝ}
    (hg_deriv : ∀ θ ≥ θ₀, HasDerivAt g (g' θ) θ)
    (hg_pos : ∀ θ ≥ θ₀, 0 < g θ)
    (hg_anti : StrictAntiOn g (Set.Ici θ₀))
    (hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0))
    (hg'_anti : AntitoneOn (fun θ => |g' θ|) (Set.Ici θ₀))
    (hgap : Filter.Tendsto (fun r => coilGap g g' θ₀ r / r ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (Q₀ : Quad) (hQ₀_sq : F Q₀ = 0) (hQ₀_nd : Q₀ 0 ≠ Q₀ 1) (hQ₀_nz : ∀ k, Q₀ k ≠ 0)
    {c₁ r₁ : ℝ} (hc₁ : 0 < c₁) (hr₁ : 0 < r₁)
    (hdet : ∀ r ∈ Set.Ioo 0 r₁,
      c₁ * r ≤ |(squareMatrix (fun k =>
        dΦ (Φ_inv (r • Q₀ k)) (e_θ (argPt (Φ_inv (r • Q₀ k)))))).det|) :
    Set.Infinite { Q : Quad | (∀ k, ∃ θ ≥ θ₀, Q k = Φ (g θ • e_r θ)) ∧ IsNondegSquare Q } := by
  set S : Set Quad := { Q : Quad | (∀ k, ∃ θ ≥ θ₀, Q k = Φ (g θ • e_r θ)) ∧ IsNondegSquare Q }
  intro hfin
  by_cases hne : S.Nonempty
  · have hfin_img : ((fun Q : Quad => ‖Q 1 - Q 0‖) '' S).Finite := hfin.image _
    have hne_img : ((fun Q : Quad => ‖Q 1 - Q 0‖) '' S).Nonempty := hne.image _
    obtain ⟨m, hm_mem, hm_min⟩ := hfin_img.exists_minimal (α := ℝ) hne_img
    rcases hm_mem with ⟨Qm, hQmS, rfl⟩
    have hm_pos : 0 < ‖Qm 1 - Qm 0‖ := norm_pos_iff.2 (sub_ne_zero.2 hQmS.2.2.symm)
    obtain ⟨θ, hθ, hFQ, hpos, hlt⟩ := theorem_boss2_spiral_caseB hR_dom hK₁_nonneg hK₂_nonneg
      hΦ_inv_right hΦ_inv_zero hΦ_inv_deriv hΦ hK₁ hK₂ hg_deriv hg_pos hg_anti hg_tendsto
      hg'_anti hgap Q₀ hQ₀_sq hQ₀_nd hQ₀_nz hc₁ hr₁ hdet ‖Qm 1 - Qm 0‖ hm_pos
    let Qnew : Quad := fun k => Φ (g (θ k) • e_r (θ k))
    have hQnewS : Qnew ∈ S :=
      ⟨fun k => ⟨θ k, hθ k, rfl⟩, hFQ, fun heq => by
        have : ‖Qnew 1 - Qnew 0‖ = 0 := by simp [heq]
        linarith⟩
    have hnotlt : ¬ ‖Qnew 1 - Qnew 0‖ < ‖Qm 1 - Qm 0‖ := by
      intro hlt'
      have hle := hm_min ⟨Qnew, hQnewS, rfl⟩ (le_of_lt hlt')
      linarith
    exact hnotlt hlt
  · obtain ⟨θ, hθ, hFQ, hpos, _⟩ := theorem_boss2_spiral_caseB hR_dom hK₁_nonneg hK₂_nonneg
      hΦ_inv_right hΦ_inv_zero hΦ_inv_deriv hΦ hK₁ hK₂ hg_deriv hg_pos hg_anti hg_tendsto
      hg'_anti hgap Q₀ hQ₀_sq hQ₀_nd hQ₀_nz hc₁ hr₁ hdet 1 zero_lt_one
    let Qnew : Quad := fun k => Φ (g (θ k) • e_r (θ k))
    have hQnewS : Qnew ∈ S :=
      ⟨fun k => ⟨θ k, hθ k, rfl⟩, hFQ, fun heq => by
        have : ‖Qnew 1 - Qnew 0‖ = 0 := by simp [heq]
        linarith⟩
    exact hne ⟨Qnew, hQnewS⟩

/-! ## Theorem 2 (Case A): Non-Similarity Linearization and Rescaled Coil Contraction -/

/-- Orthogonal rotation map `(x, y) ↦ x • w + y • rot90 w` for a vector `w ∈ ℝ²`. -/
private def rotBy (w p : Pt) : Pt := p.1 • w + p.2 • rot90 w

private lemma F_rotBy_eq_zero {w : Pt} {P : Quad} (hP : F P = 0) :
    F (fun k => rotBy w (P k)) = 0 := by
  have h0 : (P 0).1 - (P 1).1 + (P 2).1 - (P 3).1 = 0 := by simpa [F_apply_0] using congrFun hP 0
  have h1 : (P 0).2 - (P 1).2 + (P 2).2 - (P 3).2 = 0 := by simpa [F_apply_1] using congrFun hP 1
  have h2 : ((P 3).1 - (P 0).1) + ((P 1).2 - (P 0).2) = 0 := by simpa [F_apply_2] using congrFun hP 2
  have h3 : ((P 3).2 - (P 0).2) - ((P 1).1 - (P 0).1) = 0 := by simpa [F_apply_3] using congrFun hP 3
  ext i
  fin_cases i
  · change (rotBy w (P 0)).1 - (rotBy w (P 1)).1 + (rotBy w (P 2)).1 - (rotBy w (P 3)).1 = 0
    simp only [rotBy, rot90, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination w.1 * h0 - w.2 * h1
  · change (rotBy w (P 0)).2 - (rotBy w (P 1)).2 + (rotBy w (P 2)).2 - (rotBy w (P 3)).2 = 0
    simp only [rotBy, rot90, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination w.2 * h0 + w.1 * h1
  · change ((rotBy w (P 3)).1 - (rotBy w (P 0)).1) + ((rotBy w (P 1)).2 - (rotBy w (P 0)).2) = 0
    simp only [rotBy, rot90, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination w.1 * h2 - w.2 * h3
  · change ((rotBy w (P 3)).2 - (rotBy w (P 0)).2) - ((rotBy w (P 1)).1 - (rotBy w (P 0)).1) = 0
    simp only [rotBy, rot90, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination w.2 * h2 + w.1 * h3

private lemma det_squareMatrix_rotBy (w : Pt) (u : Quad) :
    (squareMatrix (fun k => rotBy w (u k))).det =
      (w.1 ^ 2 + w.2 ^ 2) ^ 2 * (squareMatrix u).det := by
  rw [det_squareMatrix_formula, det_squareMatrix_formula]
  simp only [rotBy, rot90, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma e_r_add_eq (φ t : ℝ) : e_r (φ + t) = Real.cos t • e_r φ + Real.sin t • e_θ φ := by
  apply Prod.ext
  · change Real.cos (φ + t) = Real.cos t * Real.cos φ + Real.sin t * (-Real.sin φ)
    rw [Real.cos_add]; ring
  · change Real.sin (φ + t) = Real.cos t * Real.sin φ + Real.sin t * Real.cos φ
    rw [Real.sin_add]; ring

private lemma e_θ_add_eq (φ t : ℝ) : e_θ (φ + t) = (-Real.sin t) • e_r φ + Real.cos t • e_θ φ := by
  apply Prod.ext
  · change -Real.sin (φ + t) = -Real.sin t * Real.cos φ + Real.cos t * (-Real.sin φ)
    rw [Real.sin_add]; ring
  · change Real.cos (φ + t) = -Real.sin t * Real.sin φ + Real.cos t * Real.cos φ
    rw [Real.cos_add]; ring

/-- **Non-circular ellipse transversality (Key Lemma for Theorem 4.1, Case A)**:
Every invertible linear map `A : ℝ² →L[ℝ] ℝ²` that is not a similarity maps the unit circle `S¹`
to a non-circular ellipse admitting a non-degenerate inscribed square `Q_E(k) = A(e_r(θ_k))`
with non-vanishing tangential square Jacobian `det L(A e_θ(θ_0), …, A e_θ(θ_3)) ≠ 0`
(explicitly `= 4 a² b² (a² - b²) / (a² + b²) > 0`, where `a > b > 0` are the singular values of `A`). -/
theorem exists_nondeg_ellipse_square_of_not_similarity
    (A : Pt →L[ℝ] Pt)
    (hdetA : (A (1, 0)).1 * (A (0, 1)).2 - (A (1, 0)).2 * (A (0, 1)).1 ≠ 0)
    (hnot_sim : ¬ ∃ c : ℝ, 0 < c ∧ ∀ v : Pt, euclNorm (A v) = c * euclNorm v) :
    ∃ θ : Fin 4 → ℝ,
      F (fun k => A (e_r (θ k))) = 0 ∧
      A (e_r (θ 0)) ≠ A (e_r (θ 1)) ∧
      (squareMatrix (fun k => A (e_θ (θ k)))).det ≠ 0 := by
  set p1 : Pt := A (1, 0)
  set p2 : Pt := A (0, 1)
  have hA_apply : ∀ v : Pt, A v = v.1 • p1 + v.2 • p2 := by
    intro v
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by apply Prod.ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  set M11 : ℝ := p1.1 ^ 2 + p1.2 ^ 2
  set M22 : ℝ := p2.1 ^ 2 + p2.2 ^ 2
  set M12 : ℝ := p1.1 * p2.1 + p1.2 * p2.2
  have hpair_nz : ((M11 - M22, 2 * M12) : Pt) ≠ 0 := by
    intro h0
    have hdiff : M11 - M22 = 0 := congrArg Prod.fst h0
    have hcross : 2 * M12 = 0 := congrArg Prod.snd h0
    have hM12 : M12 = 0 := by linarith
    have hM11_eq : M11 = M22 := by linarith
    have hlag : M11 * M22 - M12 ^ 2 = (p1.1 * p2.2 - p1.2 * p2.1) ^ 2 := by
      dsimp only [M11, M22, M12]; ring
    have hM11_pos : 0 < M11 := by
      have hsq_pos : 0 < (p1.1 * p2.2 - p1.2 * p2.1) ^ 2 := sq_pos_of_ne_zero hdetA
      have hM11_nn : 0 ≤ M11 := by dsimp only [M11]; positivity
      nlinarith
    apply hnot_sim
    refine ⟨Real.sqrt M11, Real.sqrt_pos.2 hM11_pos, fun v => ?_⟩
    have hsq : euclNorm (A v) ^ 2 = (Real.sqrt M11 * euclNorm v) ^ 2 := by
      rw [hA_apply v, euclNorm_sq, mul_pow, Real.sq_sqrt (le_of_lt hM11_pos), euclNorm_sq]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hid : (v.1 * p1.1 + v.2 * p2.1) ^ 2 + (v.1 * p1.2 + v.2 * p2.2) ^ 2 =
          v.1 ^ 2 * M11 + 2 * v.1 * v.2 * M12 + v.2 ^ 2 * M22 := by
        dsimp only [M11, M22, M12]; ring
      rw [hid, hM12, ← hM11_eq]; ring
    have hnn_rhs : 0 ≤ Real.sqrt M11 * euclNorm v := mul_nonneg (Real.sqrt_nonneg M11) (euclNorm_nonneg v)
    nlinarith only [hsq, euclNorm_nonneg (A v), hnn_rhs]
  -- Diagonalize `Aᵀ A` by rotating the domain by `φ = argPt (M11 - M22, 2 M12) / 2`.
  set R : ℝ := euclNorm (M11 - M22, 2 * M12)
  have hR_pos : 0 < R := euclNorm_pos_of_ne_zero hpair_nz
  set ψ : ℝ := argPt (M11 - M22, 2 * M12)
  set φ : ℝ := ψ / 2
  have hpol_R : R • e_r ψ = (M11 - M22, 2 * M12) := polar_repr hpair_nz
  have hcos2 : R * Real.cos (2 * φ) = M11 - M22 := by
    have h2 : 2 * φ = ψ := by dsimp only [φ]; ring
    rw [h2]
    simpa [e_r] using congrArg Prod.fst hpol_R
  have hsin2 : R * Real.sin (2 * φ) = 2 * M12 := by
    have h2 : 2 * φ = ψ := by dsimp only [φ]; ring
    rw [h2]
    simpa [e_r] using congrArg Prod.snd hpol_R
  set v1 : Pt := A (e_r φ)
  set v2 : Pt := A (e_θ φ)
  have hv1_eq : v1 = Real.cos φ • p1 + Real.sin φ • p2 := hA_apply (e_r φ)
  have hv2_eq : v2 = (-Real.sin φ) • p1 + Real.cos φ • p2 := hA_apply (e_θ φ)
  have hv_orth : v1.1 * v2.1 + v1.2 * v2.2 = 0 := by
    have h1 : v1.1 * v2.1 + v1.2 * v2.2 =
        -(1 / 2 : ℝ) * Real.sin (2 * φ) * (M11 - M22) + Real.cos (2 * φ) * M12 := by
      rw [hv1_eq, hv2_eq, Real.sin_two_mul, Real.cos_two_mul']
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      dsimp only [M11, M22, M12]
      ring
    have hmul : R * (v1.1 * v2.1 + v1.2 * v2.2) = 0 := by
      rw [h1]
      calc R * (-(1 / 2 : ℝ) * Real.sin (2 * φ) * (M11 - M22) + Real.cos (2 * φ) * M12)
          = -(1 / 2 : ℝ) * (R * Real.sin (2 * φ)) * (M11 - M22) + (R * Real.cos (2 * φ)) * M12 := by ring
        _ = -(1 / 2 : ℝ) * (2 * M12) * (M11 - M22) + (M11 - M22) * M12 := by rw [hsin2, hcos2]
        _ = 0 := by ring
    exact (mul_eq_zero.1 hmul).resolve_left (ne_of_gt hR_pos)
  set a : ℝ := euclNorm v1
  set b : ℝ := euclNorm v2
  have hab_diff : a ^ 2 - b ^ 2 = R := by
    have h1 : a ^ 2 - b ^ 2 = Real.cos (2 * φ) * (M11 - M22) + 2 * Real.sin (2 * φ) * M12 := by
      dsimp only [a, b]
      rw [euclNorm_sq, euclNorm_sq, hv1_eq, hv2_eq, Real.cos_two_mul', Real.sin_two_mul]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      dsimp only [M11, M22, M12]
      ring
    have hRsq : R ^ 2 = (M11 - M22) ^ 2 + (2 * M12) ^ 2 := euclNorm_sq _
    have hmul : R * (a ^ 2 - b ^ 2) = R * R := by
      rw [h1]
      calc R * (Real.cos (2 * φ) * (M11 - M22) + 2 * Real.sin (2 * φ) * M12)
          = (R * Real.cos (2 * φ)) * (M11 - M22) + (R * Real.sin (2 * φ)) * (2 * M12) := by ring
        _ = (M11 - M22) ^ 2 + (2 * M12) ^ 2 := by rw [hcos2, hsin2]; ring
        _ = R * R := by linarith [sq R]
    exact mul_left_cancel₀ (ne_of_gt hR_pos) hmul
  have hdet_v : v1.1 * v2.2 - v1.2 * v2.1 = p1.1 * p2.2 - p1.2 * p2.1 := by
    rw [hv1_eq, hv2_eq]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hcs := Real.cos_sq_add_sin_sq φ
    calc (Real.cos φ * p1.1 + Real.sin φ * p2.1) * (-Real.sin φ * p1.2 + Real.cos φ * p2.2) -
         (Real.cos φ * p1.2 + Real.sin φ * p2.2) * (-Real.sin φ * p1.1 + Real.cos φ * p2.1)
        = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (p1.1 * p2.2 - p1.2 * p2.1) := by ring
      _ = p1.1 * p2.2 - p1.2 * p2.1 := by rw [hcs, one_mul]
  have hab_prod : a ^ 2 * b ^ 2 = (p1.1 * p2.2 - p1.2 * p2.1) ^ 2 := by
    dsimp only [a, b]
    rw [euclNorm_sq, euclNorm_sq, ← hdet_v]
    have hlag : (v1.1 ^ 2 + v1.2 ^ 2) * (v2.1 ^ 2 + v2.2 ^ 2) =
        (v1.1 * v2.1 + v1.2 * v2.2) ^ 2 + (v1.1 * v2.2 - v1.2 * v2.1) ^ 2 := by ring
    rw [hlag, hv_orth]; ring
  have ha_pos : 0 < a := by
    have hpos : 0 < a ^ 2 * b ^ 2 := by rw [hab_prod]; exact sq_pos_of_ne_zero hdetA
    have ha_nn : 0 ≤ a := euclNorm_nonneg v1
    rcases eq_or_lt_of_le ha_nn with ha0 | hlt
    · exfalso; rw [← ha0] at hpos; norm_num at hpos
    · exact hlt
  have hb_pos : 0 < b := by
    have hpos : 0 < a ^ 2 * b ^ 2 := by rw [hab_prod]; exact sq_pos_of_ne_zero hdetA
    have hb_nn : 0 ≤ b := euclNorm_nonneg v2
    rcases eq_or_lt_of_le hb_nn with hb0 | hlt
    · exfalso; rw [← hb0] at hpos; norm_num at hpos
    · exact hlt
  -- Unit orthogonal frame `w1 = a⁻¹ • v1`, `w2 = b⁻¹ • v2`.
  set w1 : Pt := a⁻¹ • v1
  set w2 : Pt := b⁻¹ • v2
  have hw1_unit : w1.1 ^ 2 + w1.2 ^ 2 = 1 := by
    dsimp only [w1]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hsq : v1.1 ^ 2 + v1.2 ^ 2 = a ^ 2 := (euclNorm_sq v1).symm
    have hne : a ≠ 0 := ne_of_gt ha_pos
    calc (a⁻¹ * v1.1) ^ 2 + (a⁻¹ * v1.2) ^ 2 = (a ^ 2)⁻¹ * (v1.1 ^ 2 + v1.2 ^ 2) := by ring
      _ = (a ^ 2)⁻¹ * a ^ 2 := by rw [hsq]
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hne)
  have hw2_unit : w2.1 ^ 2 + w2.2 ^ 2 = 1 := by
    dsimp only [w2]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hsq : v2.1 ^ 2 + v2.2 ^ 2 = b ^ 2 := (euclNorm_sq v2).symm
    have hne : b ≠ 0 := ne_of_gt hb_pos
    calc (b⁻¹ * v2.1) ^ 2 + (b⁻¹ * v2.2) ^ 2 = (b ^ 2)⁻¹ * (v2.1 ^ 2 + v2.2 ^ 2) := by ring
      _ = (b ^ 2)⁻¹ * b ^ 2 := by rw [hsq]
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hne)
  have hw_orth : w1.1 * w2.1 + w1.2 * w2.2 = 0 := by
    dsimp only [w1, w2]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc a⁻¹ * v1.1 * (b⁻¹ * v2.1) + a⁻¹ * v1.2 * (b⁻¹ * v2.2)
        = a⁻¹ * b⁻¹ * (v1.1 * v2.1 + v1.2 * v2.2) := by ring
      _ = 0 := by rw [hv_orth, mul_zero]
  have hw2_cases : w2 = rot90 w1 ∨ w2 = -(rot90 w1) := by
    have hlag : (w1.1 * w2.2 - w1.2 * w2.1) ^ 2 = 1 := by
      have h : (w1.1 ^ 2 + w1.2 ^ 2) * (w2.1 ^ 2 + w2.2 ^ 2) =
          (w1.1 * w2.1 + w1.2 * w2.2) ^ 2 + (w1.1 * w2.2 - w1.2 * w2.1) ^ 2 := by ring
      rw [hw1_unit, hw2_unit, hw_orth] at h; linarith only [h]
    rcases sq_eq_one_iff.1 hlag with hpos1 | hneg1
    · left
      have hsum : (w2.1 + w1.2) ^ 2 + (w2.2 - w1.1) ^ 2 = 0 := by
        calc (w2.1 + w1.2) ^ 2 + (w2.2 - w1.1) ^ 2
            = (w2.1 ^ 2 + w2.2 ^ 2) + (w1.1 ^ 2 + w1.2 ^ 2) - 2 * (w1.1 * w2.2 - w1.2 * w2.1) := by ring
          _ = 0 := by rw [hw1_unit, hw2_unit, hpos1]; ring
      have h1sq : (w2.1 + w1.2) ^ 2 = 0 := by
        linarith only [hsum, sq_nonneg (w2.1 + w1.2), sq_nonneg (w2.2 - w1.1)]
      have h2sq : (w2.2 - w1.1) ^ 2 = 0 := by
        linarith only [hsum, sq_nonneg (w2.1 + w1.2), sq_nonneg (w2.2 - w1.1)]
      have h1 : w2.1 + w1.2 = 0 := sq_eq_zero_iff.1 h1sq
      have h2 : w2.2 - w1.1 = 0 := sq_eq_zero_iff.1 h2sq
      apply Prod.ext <;> simp [rot90] <;> linarith only [h1, h2]
    · right
      have hsum : (w2.1 - w1.2) ^ 2 + (w2.2 + w1.1) ^ 2 = 0 := by
        calc (w2.1 - w1.2) ^ 2 + (w2.2 + w1.1) ^ 2
            = (w2.1 ^ 2 + w2.2 ^ 2) + (w1.1 ^ 2 + w1.2 ^ 2) + 2 * (w1.1 * w2.2 - w1.2 * w2.1) := by ring
          _ = 0 := by rw [hw1_unit, hw2_unit, hneg1]; ring
      have h1sq : (w2.1 - w1.2) ^ 2 = 0 := by
        linarith only [hsum, sq_nonneg (w2.1 - w1.2), sq_nonneg (w2.2 + w1.1)]
      have h2sq : (w2.2 + w1.1) ^ 2 = 0 := by
        linarith only [hsum, sq_nonneg (w2.1 - w1.2), sq_nonneg (w2.2 + w1.1)]
      have h1 : w2.1 - w1.2 = 0 := sq_eq_zero_iff.1 h1sq
      have h2 : w2.2 + w1.1 = 0 := sq_eq_zero_iff.1 h2sq
      apply Prod.ext <;> simp [rot90] <;> linarith only [h1, h2]
  have hv1_w : A (e_r φ) = a • w1 := by
    change v1 = a • w1
    dsimp only [w1]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ha_pos), one_smul]
  have hv2_w : A (e_θ φ) = b • w2 := by
    change v2 = b • w2
    dsimp only [w2]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hb_pos), one_smul]
  -- Ellipse square angle `θE = argPt (b, a)` so `cos θE = b / S`, `sin θE = a / S`, `S = √(a² + b²)`.
  set S : ℝ := euclNorm (b, a)
  have hba_nz : ((b, a) : Pt) ≠ 0 := by
    intro h
    have hb0 : b = 0 := by simpa using congrArg Prod.fst h
    linarith
  have hS_pos : 0 < S := euclNorm_pos_of_ne_zero hba_nz
  have hS_sq : S ^ 2 = b ^ 2 + a ^ 2 := euclNorm_sq (b, a)
  set θE : ℝ := argPt (b, a)
  have hpol_E : S • e_r θE = (b, a) := polar_repr hba_nz
  have hcosE : Real.cos θE = b / S := by
    have h1 : S * Real.cos θE = b := by simpa [e_r] using congrArg Prod.fst hpol_E
    exact (eq_div_iff (ne_of_gt hS_pos)).2 (by linarith)
  have hsinE : Real.sin θE = a / S := by
    have h1 : S * Real.sin θE = a := by simpa [e_r] using congrArg Prod.snd hpol_E
    exact (eq_div_iff (ne_of_gt hS_pos)).2 (by linarith)
  set d : ℝ := a * b / S
  have hd_pos : 0 < d := by positivity
  -- Common square `Qstd = ![(d, -d), (d, d), (-d, d), (-d, -d)]`.
  let Qstd : Quad := ![(d, -d), (d, d), (-d, d), (-d, -d)]
  have hQstd_sq : F Qstd = 0 := by
    ext i; fin_cases i <;> simp [F_apply, F_fun, Qstd] <;> ring
  have hrot_ne : rotBy w1 (Qstd 0) ≠ rotBy w1 (Qstd 1) := by
    intro heq
    have hsub : rotBy w1 (Qstd 1) - rotBy w1 (Qstd 0) = (2 * d) • rot90 w1 := by
      apply Prod.ext <;> simp [rotBy, rot90, Qstd] <;> ring
    rw [heq, sub_self] at hsub
    have h1 : (2 * d * (-w1.2)) ^ 2 + (2 * d * w1.1) ^ 2 = 0 := by
      have hf := congrArg Prod.fst hsub.symm
      have hs := congrArg Prod.snd hsub.symm
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, rot90, Prod.fst_zero, Prod.snd_zero] at hf hs
      rw [hf, hs]; norm_num
    have h2 : (2 * d * (-w1.2)) ^ 2 + (2 * d * w1.1) ^ 2 = (2 * d) ^ 2 * (w1.1 ^ 2 + w1.2 ^ 2) := by ring
    rw [h2, hw1_unit, mul_one] at h1
    nlinarith [sq_pos_of_pos (show 0 < 2 * d by positivity)]
  -- Case split on orientation of `(w1, w2)`.
  have hrotBy_pos : ∀ c1 c2 : ℝ, c1 • (a • w1) + c2 • (b • rot90 w1) = rotBy w1 (c1 * a, c2 * b) := by
    intro c1 c2; apply Prod.ext <;> simp [rotBy, rot90] <;> ring
  have hrotBy_neg : ∀ c1 c2 : ℝ, c1 • (a • w1) + c2 • (b • -rot90 w1) = rotBy w1 (c1 * a, -(c2 * b)) := by
    intro c1 c2; apply Prod.ext <;> simp [rotBy, rot90] <;> ring
  rcases hw2_cases with hw2_pos | hw2_neg
  · -- Orientation-preserving case `w2 = rot90 w1`.
    let t : Fin 4 → ℝ := ![-θE, θE, Real.pi - θE, θE + Real.pi]
    have hQ_eq : (fun k => A (e_r (φ + t k))) = (fun k => rotBy w1 (Qstd k)) := by
      funext k
      rw [e_r_add_eq, map_add, map_smul, map_smul, hv1_w, hv2_w, hw2_pos, hrotBy_pos]
      congr 1
      fin_cases k <;>
        (apply Prod.ext <;>
          simp [t, Qstd, d, Real.cos_pi_sub, Real.sin_pi_sub,
            Real.cos_add_pi, Real.sin_add_pi, hcosE, hsinE] <;> ring)
    refine ⟨fun k => φ + t k, ?_, ?_, ?_⟩
    · rw [hQ_eq]
      exact F_rotBy_eq_zero hQstd_sq
    · rw [congrFun hQ_eq 0, congrFun hQ_eq 1]
      exact hrot_ne
    · set x := a ^ 2 / S
      set y := b ^ 2 / S
      let ustd : Quad := ![(x, y), (-x, y), (-x, -y), (x, -y)]
      have hu_eq : (fun k => A (e_θ (φ + t k))) = (fun k => rotBy w1 (ustd k)) := by
        funext k
        rw [e_θ_add_eq, map_add, map_smul, map_smul, hv1_w, hv2_w, hw2_pos, hrotBy_pos]
        congr 1
        fin_cases k <;>
          (apply Prod.ext <;>
            simp [t, ustd, x, y, Real.cos_pi_sub, Real.sin_pi_sub,
              Real.cos_add_pi, Real.sin_add_pi, hcosE, hsinE] <;> ring)
      rw [hu_eq, det_squareMatrix_rotBy, hw1_unit, one_pow, one_mul, det_squareMatrix_formula]
      have hdet_val : ((ustd 0).1 * (ustd 2).2 - (ustd 0).2 * (ustd 2).1) *
            ((ustd 1).1 * (ustd 3).2 - (ustd 1).2 * (ustd 3).1) +
          ((ustd 0).1 * (ustd 2).1 - (ustd 0).2 * (ustd 2).2) *
            (-(ustd 1).1 * (ustd 3).2 - (ustd 1).2 * (ustd 3).1) +
          ((ustd 0).1 * (ustd 2).2 + (ustd 0).2 * (ustd 2).1) *
            ((ustd 1).1 * (ustd 3).1 - (ustd 1).2 * (ustd 3).2) =
          4 * x * y * (x ^ 2 - y ^ 2) := by
        simp [ustd]
        ring
      rw [hdet_val]
      have hx_pos : 0 < x := by positivity
      have hy_pos : 0 < y := by positivity
      have hxy : y < x := by
        dsimp only [x, y]
        exact div_lt_div_of_pos_right (by linarith only [hab_diff, hR_pos]) hS_pos
      have hdiff_pos : 0 < x ^ 2 - y ^ 2 := by nlinarith only [hx_pos, hy_pos, hxy]
      exact ne_of_gt (by positivity)
  · -- Orientation-reversing case `w2 = -rot90 w1`.
    let t : Fin 4 → ℝ := ![θE, -θE, θE + Real.pi, Real.pi - θE]
    have hQ_eq : (fun k => A (e_r (φ + t k))) = (fun k => rotBy w1 (Qstd k)) := by
      funext k
      rw [e_r_add_eq, map_add, map_smul, map_smul, hv1_w, hv2_w, hw2_neg, hrotBy_neg]
      congr 1
      fin_cases k <;>
        (apply Prod.ext <;>
          simp [t, Qstd, d, Real.cos_pi_sub, Real.sin_pi_sub,
            Real.cos_add_pi, Real.sin_add_pi, hcosE, hsinE] <;> ring)
    refine ⟨fun k => φ + t k, ?_, ?_, ?_⟩
    · rw [hQ_eq]
      exact F_rotBy_eq_zero hQstd_sq
    · rw [congrFun hQ_eq 0, congrFun hQ_eq 1]
      exact hrot_ne
    · set x := a ^ 2 / S
      set y := b ^ 2 / S
      let ustd : Quad := ![(-x, -y), (x, -y), (x, y), (-x, y)]
      have hu_eq : (fun k => A (e_θ (φ + t k))) = (fun k => rotBy w1 (ustd k)) := by
        funext k
        rw [e_θ_add_eq, map_add, map_smul, map_smul, hv1_w, hv2_w, hw2_neg, hrotBy_neg]
        congr 1
        fin_cases k <;>
          (apply Prod.ext <;>
            simp [t, ustd, x, y, Real.cos_pi_sub, Real.sin_pi_sub,
              Real.cos_add_pi, Real.sin_add_pi, hcosE, hsinE] <;> ring)
      rw [hu_eq, det_squareMatrix_rotBy, hw1_unit, one_pow, one_mul, det_squareMatrix_formula]
      have hdet_val : ((ustd 0).1 * (ustd 2).2 - (ustd 0).2 * (ustd 2).1) *
            ((ustd 1).1 * (ustd 3).2 - (ustd 1).2 * (ustd 3).1) +
          ((ustd 0).1 * (ustd 2).1 - (ustd 0).2 * (ustd 2).2) *
            (-(ustd 1).1 * (ustd 3).2 - (ustd 1).2 * (ustd 3).1) +
          ((ustd 0).1 * (ustd 2).2 + (ustd 0).2 * (ustd 2).1) *
            ((ustd 1).1 * (ustd 3).1 - (ustd 1).2 * (ustd 3).2) =
          4 * x * y * (x ^ 2 - y ^ 2) := by
        simp [ustd]
        ring
      rw [hdet_val]
      have hx_pos : 0 < x := by positivity
      have hy_pos : 0 < y := by positivity
      have hxy : y < x := by
        dsimp only [x, y]
        exact div_lt_div_of_pos_right (by linarith only [hab_diff, hR_pos]) hS_pos
      have hdiff_pos : 0 < x ^ 2 - y ^ 2 := by nlinarith only [hx_pos, hy_pos, hxy]
      exact ne_of_gt (by positivity)

/-- Rescaled one-shot arc error and Lipschitz estimate for Case A:
for `C(s) = r⁻¹ • Φ(g(θ* + s) • e_r(θt + s))` on `[-h, h]` with `h ≤ 1/2` and `Δ ≤ r`,
the remainder `E(s) = C(s) - dΦ₀(e_r θt) - s • dΦ₀(e_θ θt)` obeys
`‖E(0)‖ ≤ 4 K₂ r + K₁ (Δ / r)` and `‖E(s₁) - E(s₂)‖ ≤ (8 K₂ r + K₁ (2 Δ / r + h)) |s₁ - s₂|`. -/
private lemma spiral_arc_error_and_lipschitz_caseA
    {Φ : Pt → Pt} {dΦ : Pt → (Pt →L[ℝ] Pt)} {R_dom K₁ K₂ : ℝ}
    (hK₁_nonneg : 0 ≤ K₁) (hK₂_nonneg : 0 ≤ K₂)
    (hΦ_zero : Φ 0 = 0)
    (hΦ : ∀ p, HasFDerivAt Φ (dΦ p) p)
    (hK₁ : ∀ p ∈ disk R_dom, ‖dΦ p‖ ≤ K₁)
    (hK₂ : ∀ p ∈ disk R_dom, ∀ q ∈ disk R_dom, ‖dΦ p - dΦ q‖ ≤ K₂ * ‖p - q‖)
    {g g' : ℝ → ℝ} {θ₀ : ℝ}
    (hg_deriv : ∀ θ ≥ θ₀, HasDerivAt g (g' θ) θ)
    (hg_pos : ∀ θ ≥ θ₀, 0 < g θ)
    {r θt θStar Δ h : ℝ}
    (hr_pos : 0 < r) (hΔ_nonneg : 0 ≤ Δ) (hΔ_le_r : Δ ≤ r)
    (hh_nonneg : 0 ≤ h) (hh_le : h ≤ 1 / 2)
    (hR_dom : 2 * r ≤ R_dom)
    (hcoil : ∀ δ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      θ₀ ≤ θStar + δ ∧ |g (θStar + δ) - r| ≤ Δ ∧ |g' (θStar + δ)| ≤ Δ) :
    let qE : Pt := dΦ 0 (e_r θt)
    let uE : Pt := dΦ 0 (e_θ θt)
    let C : ℝ → Pt := fun s => r⁻¹ • Φ (g (θStar + s) • e_r (θt + s))
    ‖C 0 - qE‖ ≤ 4 * K₂ * r + K₁ * (Δ / r) ∧
    ∀ s₁ ∈ Set.Icc (-h) h, ∀ s₂ ∈ Set.Icc (-h) h,
      ‖(C s₁ - qE - s₁ • uE) - (C s₂ - qE - s₂ • uE)‖ ≤
        (8 * K₂ * r + K₁ * (2 * (Δ / r) + h)) * |s₁ - s₂| := by
  intro qE uE C
  have h0_disk : (0 : Pt) ∈ disk R_dom := by
    change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ R_dom ^ 2; nlinarith [sq_nonneg R_dom]
  have hK1_0 : ‖dΦ 0‖ ≤ K₁ := hK₁ 0 h0_disk
  have hτ_disk : ∀ s ∈ Set.Icc (-h) h, g (θStar + s) • e_r (θt + s) ∈ disk R_dom := by
    intro s hs
    have hs_half : s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hc := hcoil s hs_half
    have hg0 : 0 ≤ g (θStar + s) := le_of_lt (hg_pos _ hc.1)
    have hgR : g (θStar + s) ≤ R_dom := by
      have := (abs_le.1 hc.2.1).2; linarith
    exact mem_disk_polar hg0 hgR _
  -- Quadratic Taylor remainder `‖Φ p - dΦ 0 p‖ ≤ K₂ * (2 * r)^2` for `p ∈ disk (2 * r)`.
  have hTaylor : ∀ p ∈ disk (2 * r), ‖Φ p - dΦ 0 p‖ ≤ K₂ * (2 * r) ^ 2 := by
    intro p hp
    have hsub_disk : ∀ q ∈ disk (2 * r), q ∈ disk R_dom := by
      intro q hq
      change q.1 ^ 2 + q.2 ^ 2 ≤ R_dom ^ 2
      have hq' : q.1 ^ 2 + q.2 ^ 2 ≤ (2 * r) ^ 2 := hq
      nlinarith
    have h0_2r : (0 : Pt) ∈ disk (2 * r) := by
      change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ (2 * r) ^ 2; nlinarith [sq_nonneg (2 * r)]
    have hderiv_diff : ∀ q ∈ disk (2 * r),
        HasFDerivWithinAt (fun x => Φ x - dΦ 0 x) (dΦ q - dΦ 0) (disk (2 * r)) q :=
      fun q _ => ((hΦ q).sub (dΦ 0).hasFDerivAt).hasFDerivWithinAt
    have hbound_diff : ∀ q ∈ disk (2 * r), ‖dΦ q - dΦ 0‖ ≤ K₂ * (2 * r) := by
      intro q hq
      have hq_norm : ‖q‖ ≤ 2 * r :=
        (norm_le_euclNorm q).trans ((mem_disk_iff_euclNorm (by positivity)).1 hq)
      calc ‖dΦ q - dΦ 0‖ ≤ K₂ * ‖q - 0‖ := hK₂ q (hsub_disk q hq) 0 h0_disk
        _ = K₂ * ‖q‖ := by rw [sub_zero]
        _ ≤ K₂ * (2 * r) := mul_le_mul_of_nonneg_left hq_norm hK₂_nonneg
    have hmvt := (convex_disk (2 * r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hderiv_diff hbound_diff h0_2r hp
    simp only [hΦ_zero, map_zero, sub_self, sub_zero] at hmvt
    have hp_norm : ‖p‖ ≤ 2 * r :=
      (norm_le_euclNorm p).trans ((mem_disk_iff_euclNorm (by positivity)).1 hp)
    calc ‖Φ p - dΦ 0 p‖ ≤ (K₂ * (2 * r)) * ‖p‖ := hmvt
      _ ≤ (K₂ * (2 * r)) * (2 * r) := mul_le_mul_of_nonneg_left hp_norm (by positivity)
      _ = K₂ * (2 * r) ^ 2 := by ring
  -- Part 1: estimate at `s = 0`.
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-h) h := ⟨by linarith, by linarith⟩
  have hC0 : ‖C 0 - qE‖ ≤ 4 * K₂ * r + K₁ * (Δ / r) := by
    have hc0 := hcoil 0 ⟨by norm_num, by norm_num⟩
    set p0 : Pt := g (θStar + 0) • e_r (θt + 0)
    have hp0_2r : p0 ∈ disk (2 * r) := by
      have hg0 : 0 ≤ g (θStar + 0) := le_of_lt (hg_pos _ hc0.1)
      have hg2 : g (θStar + 0) ≤ 2 * r := by linarith [(abs_le.1 hc0.2.1).2]
      exact mem_disk_polar hg0 hg2 _
    have hsplit : C 0 - qE = r⁻¹ • ((Φ p0 - dΦ 0 p0) + dΦ 0 (p0 - r • e_r θt)) := by
      have hr1 : r⁻¹ • dΦ 0 (r • e_r θt) = qE := by
        dsimp only [qE]
        rw [map_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hr_pos), one_smul]
      dsimp only [C]
      rw [map_sub, smul_add, smul_sub, smul_sub, hr1]
      abel
    rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr_pos)]
    have h1 : ‖Φ p0 - dΦ 0 p0‖ ≤ 4 * K₂ * r ^ 2 := by
      have := hTaylor p0 hp0_2r; linarith
    have h2 : ‖dΦ 0 (p0 - r • e_r θt)‖ ≤ K₁ * Δ := by
      have hpdiff : ‖p0 - r • e_r θt‖ ≤ Δ := by
        have heq : p0 - r • e_r θt = (g θStar - r) • e_r θt := by
          dsimp only [p0]; simp [sub_smul]
        rw [heq, norm_smul, Real.norm_eq_abs]
        calc |g θStar - r| * ‖e_r θt‖ ≤ Δ * 1 :=
              mul_le_mul (by simpa using hc0.2.1) (norm_e_r_le _) (norm_nonneg _) hΔ_nonneg
          _ = Δ := mul_one _
      calc ‖dΦ 0 (p0 - r • e_r θt)‖ ≤ ‖dΦ 0‖ * ‖p0 - r • e_r θt‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K₁ * Δ := mul_le_mul hK1_0 hpdiff (norm_nonneg _) hK₁_nonneg
    have htot : ‖(Φ p0 - dΦ 0 p0) + dΦ 0 (p0 - r • e_r θt)‖ ≤ 4 * K₂ * r ^ 2 + K₁ * Δ :=
      (norm_add_le _ _).trans (add_le_add h1 h2)
    calc r⁻¹ * ‖(Φ p0 - dΦ 0 p0) + dΦ 0 (p0 - r • e_r θt)‖
        ≤ r⁻¹ * (4 * K₂ * r ^ 2 + K₁ * Δ) := mul_le_mul_of_nonneg_left htot (le_of_lt (inv_pos.2 hr_pos))
      _ = 4 * K₂ * r + K₁ * (Δ / r) := by field_simp [ne_of_gt hr_pos]
  -- Part 2: Lipschitz bound on `[-h, h]` via MVT.
  refine ⟨hC0, ?_⟩
  set E : ℝ → Pt := fun s => C s - qE - s • uE
  set E' : ℝ → Pt := fun s =>
    r⁻¹ • dΦ (g (θStar + s) • e_r (θt + s))
      (g' (θStar + s) • e_r (θt + s) + g (θStar + s) • e_θ (θt + s)) - uE
  have hE_deriv : ∀ s ∈ Set.Icc (-h) h, HasDerivAt E (E' s) s := by
    intro s hs
    have hs_half : s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hc := hcoil s hs_half
    have harg1 : HasDerivAt (fun t : ℝ => θStar + t) 1 s := (hasDerivAt_id s).const_add θStar
    have harg2 : HasDerivAt (fun t : ℝ => θt + t) 1 s := (hasDerivAt_id s).const_add θt
    have hg_d : HasDerivAt (fun t : ℝ => g (θStar + t)) (g' (θStar + s)) s := by
      have h : HasDerivAt (g ∘ fun t : ℝ => θStar + t) (g' (θStar + s) * 1) s :=
        (hg_deriv (θStar + s) hc.1).comp s harg1
      rw [mul_one] at h
      exact h
    have her_d : HasDerivAt (fun t : ℝ => e_r (θt + t)) (e_θ (θt + s)) s := by
      have hcos : HasDerivAt (fun t : ℝ => Real.cos (θt + t)) (-Real.sin (θt + s)) s := by
        simpa only [mul_one] using harg2.cos
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (θt + t)) (Real.cos (θt + s)) s := by
        simpa only [mul_one] using harg2.sin
      exact hcos.prodMk hsin
    have hτ_d : HasDerivAt (fun t : ℝ => g (θStar + t) • e_r (θt + t))
        (g' (θStar + s) • e_r (θt + s) + g (θStar + s) • e_θ (θt + s)) s := by
      have h := hg_d.smul her_d
      rw [add_comm] at h
      exact h
    have hC_d : HasDerivAt C (r⁻¹ • dΦ (g (θStar + s) • e_r (θt + s))
        (g' (θStar + s) • e_r (θt + s) + g (θStar + s) • e_θ (θt + s))) s :=
      ((hΦ _).comp_hasDerivAt s hτ_d).const_smul r⁻¹
    have hlin_d : HasDerivAt (fun t : ℝ => t • uE) uE s := by
      simpa using (hasDerivAt_id s).smul_const uE
    exact (hC_d.sub_const qE).sub hlin_d
  have hE'_bound : ∀ s ∈ Set.Icc (-h) h, ‖E' s‖ ≤ 8 * K₂ * r + K₁ * (2 * (Δ / r) + h) := by
    intro s hs
    have hs_half : s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hc := hcoil s hs_half
    have hs_abs : |s| ≤ h := abs_le.2 hs
    set τs : Pt := g (θStar + s) • e_r (θt + s)
    set v_s : Pt := (g' (θStar + s) / r) • e_r (θt + s) + (g (θStar + s) / r) • e_θ (θt + s)
    have hτ_norm : ‖τs‖ ≤ 2 * r := by
      have hg0 : 0 ≤ g (θStar + s) := le_of_lt (hg_pos _ hc.1)
      have hg2 : g (θStar + s) ≤ 2 * r := by linarith [(abs_le.1 hc.2.1).2]
      dsimp only [τs]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hg0]
      calc g (θStar + s) * ‖e_r (θt + s)‖ ≤ (2 * r) * 1 :=
            mul_le_mul hg2 (norm_e_r_le _) (norm_nonneg _) (by positivity)
        _ = 2 * r := mul_one _
    have hv_diff : ‖v_s - e_θ θt‖ ≤ 2 * (Δ / r) + h := by
      have hsplit : v_s - e_θ θt =
          (g' (θStar + s) / r) • e_r (θt + s) +
          ((g (θStar + s) - r) / r) • e_θ (θt + s) +
          (e_θ (θt + s) - e_θ θt) := by
        apply Prod.ext <;> simp [v_s, sub_div, div_self (ne_of_gt hr_pos)] <;> ring
      rw [hsplit]
      have ha1 : ‖(g' (θStar + s) / r) • e_r (θt + s)‖ ≤ Δ / r := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr_pos]
        calc |g' (θStar + s)| / r * ‖e_r (θt + s)‖ ≤ (Δ / r) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right hc.2.2 (le_of_lt hr_pos))
                (norm_e_r_le _) (norm_nonneg _) (by positivity)
          _ = Δ / r := mul_one _
      have ha2 : ‖((g (θStar + s) - r) / r) • e_θ (θt + s)‖ ≤ Δ / r := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr_pos]
        calc |g (θStar + s) - r| / r * ‖e_θ (θt + s)‖ ≤ (Δ / r) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right hc.2.1 (le_of_lt hr_pos))
                (norm_e_θ_le _) (norm_nonneg _) (by positivity)
          _ = Δ / r := mul_one _
      have ha3 : ‖e_θ (θt + s) - e_θ θt‖ ≤ h := by
        have hsub : |(θt + s) - θt| = |s| := by rw [add_sub_cancel_left]
        exact (hsub ▸ norm_e_θ_sub_le _ _).trans hs_abs
      have htri := (norm_add_le ((g' (θStar + s) / r) • e_r (θt + s) +
          ((g (θStar + s) - r) / r) • e_θ (θt + s)) (e_θ (θt + s) - e_θ θt)).trans
          (add_le_add (norm_add_le _ _) le_rfl)
      linarith
    have hv_norm : ‖v_s‖ ≤ 4 := by
      have htri : ‖v_s‖ ≤ ‖v_s - e_θ θt‖ + ‖e_θ θt‖ := by
        simpa [sub_add_cancel] using norm_add_le (v_s - e_θ θt) (e_θ θt)
      have hΔr : Δ / r ≤ 1 := (div_le_one hr_pos).2 hΔ_le_r
      linarith [norm_e_θ_le θt]
    have hE'eq : E' s = (dΦ τs - dΦ 0) v_s + dΦ 0 (v_s - e_θ θt) := by
      have hsm : r⁻¹ • dΦ τs (g' (θStar + s) • e_r (θt + s) + g (θStar + s) • e_θ (θt + s)) =
          dΦ τs v_s := by
        rw [← map_smul]
        congr 1
        apply Prod.ext <;> simp [v_s, div_eq_inv_mul] <;> ring
      dsimp only [E', uE]
      rw [hsm, sub_apply, map_sub]
      abel
    rw [hE'eq]
    have hb1 : ‖(dΦ τs - dΦ 0) v_s‖ ≤ 8 * K₂ * r := by
      calc ‖(dΦ τs - dΦ 0) v_s‖ ≤ ‖dΦ τs - dΦ 0‖ * ‖v_s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K₂ * ‖τs - 0‖) * 4 :=
            mul_le_mul (hK₂ τs (hτ_disk s hs) 0 h0_disk) hv_norm (norm_nonneg _) (by positivity)
        _ = 4 * K₂ * ‖τs‖ := by rw [sub_zero]; ring
        _ ≤ 4 * K₂ * (2 * r) := by nlinarith
        _ = 8 * K₂ * r := by ring
    have hb2 : ‖dΦ 0 (v_s - e_θ θt)‖ ≤ K₁ * (2 * (Δ / r) + h) := by
      calc ‖dΦ 0 (v_s - e_θ θt)‖ ≤ ‖dΦ 0‖ * ‖v_s - e_θ θt‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K₁ * (2 * (Δ / r) + h) := mul_le_mul hK1_0 hv_diff (norm_nonneg _) hK₁_nonneg
    exact (norm_add_le _ _).trans (add_le_add hb1 hb2)
  intro s₁ hs₁ s₂ hs₂
  have hmvt := (convex_Icc (-h) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hE_deriv s hs).hasDerivWithinAt) hE'_bound hs₂ hs₁
  simpa [E, Real.norm_eq_abs] using hmvt

set_option maxHeartbeats 400000 in
/-- **Theorem 4.1 (Concentric-Coil Spiral Theorem, Case A)**:
Let `Φ` be `C²` near `0` with `Φ(0) = 0` and invertible non-similarity differential `dΦ₀`
(so `dΦ₀(S¹)` is a non-circular ellipse), and let `σ(θ) = g(θ) e_r(θ)` be a convex decreasing
spiral arm with `Δ(r) / r → 0` as `r → 0⁺`.
Then for every `ε > 0`, `Φ(σ)` contains a non-degenerate inscribed square of `ℓ^∞`-side length
in `(0, ε)`. -/
theorem theorem_boss2_spiral_caseA
    {Φ : Pt → Pt} {dΦ : Pt → (Pt →L[ℝ] Pt)}
    {R_dom K₁ K₂ : ℝ} (hR_dom : 0 < R_dom) (hK₁_nonneg : 0 ≤ K₁) (hK₂_nonneg : 0 ≤ K₂)
    (hΦ_zero : Φ 0 = 0)
    (hΦ : ∀ p, HasFDerivAt Φ (dΦ p) p)
    (hK₁ : ∀ p ∈ disk R_dom, ‖dΦ p‖ ≤ K₁)
    (hK₂ : ∀ p ∈ disk R_dom, ∀ q ∈ disk R_dom, ‖dΦ p - dΦ q‖ ≤ K₂ * ‖p - q‖)
    (hdetA : (dΦ 0 (1, 0)).1 * (dΦ 0 (0, 1)).2 - (dΦ 0 (1, 0)).2 * (dΦ 0 (0, 1)).1 ≠ 0)
    (hnot_sim : ¬ ∃ c : ℝ, 0 < c ∧ ∀ v : Pt, euclNorm (dΦ 0 v) = c * euclNorm v)
    {g g' : ℝ → ℝ} {θ₀ : ℝ}
    (hg_deriv : ∀ θ ≥ θ₀, HasDerivAt g (g' θ) θ)
    (hg_pos : ∀ θ ≥ θ₀, 0 < g θ)
    (hg_anti : StrictAntiOn g (Set.Ici θ₀))
    (hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0))
    (hg'_anti : AntitoneOn (fun θ => |g' θ|) (Set.Ici θ₀))
    (hgap : Filter.Tendsto (fun r => coilGap g g' θ₀ r / r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∀ ε > 0, ∃ θ : Fin 4 → ℝ, (∀ k, θ₀ ≤ θ k) ∧
      let Q : Quad := fun k => Φ (g (θ k) • e_r (θ k))
      F Q = 0 ∧ 0 < ‖Q 1 - Q 0‖ ∧ ‖Q 1 - Q 0‖ < ε := by
  intro ε hε
  obtain ⟨θE, hQE_sq, hQE_nd, hdet_nz⟩ :=
    exists_nondeg_ellipse_square_of_not_similarity (dΦ 0) hdetA hnot_sim
  let QE : Quad := fun k => dΦ 0 (e_r (θE k))
  let uE : Quad := fun k => dΦ 0 (e_θ (θE k))
  set s0 : ℝ := ‖QE 1 - QE 0‖
  have hs0_pos : 0 < s0 := norm_pos_iff.2 (sub_ne_zero.2 hQE_nd.symm)
  have h0_disk : (0 : Pt) ∈ disk R_dom := by
    change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ R_dom ^ 2; nlinarith [sq_nonneg R_dom]
  have huE_norm : ‖uE‖ ≤ K₁ := by
    rw [pi_norm_le_iff_of_nonneg hK₁_nonneg]
    intro k
    calc ‖dΦ 0 (e_θ (θE k))‖ ≤ ‖dΦ 0‖ * ‖e_θ (θE k)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K₁ * 1 := mul_le_mul (hK₁ 0 h0_disk) (norm_e_θ_le _) (norm_nonneg _) hK₁_nonneg
      _ = K₁ := mul_one _
  let L_equiv := L_op_equiv uE hdet_nz
  obtain ⟨C_E, hCE_pos, hCE_ge⟩ : ∃ C_E : ℝ, 0 < C_E ∧
      192 * K₁ ^ 3 / |(squareMatrix uE).det| ≤ C_E :=
    ⟨192 * K₁ ^ 3 / |(squareMatrix uE).det| + 1, by positivity, by linarith⟩
  have hCE : ‖(L_equiv.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C_E :=
    (norm_L_op_equiv_symm_le_cramer uE hdet_nz hK₁_nonneg huE_norm).trans hCE_ge
  -- Fix `r`-independent half-width `h := min (1/2) (1 / (16 * C_E * (K₁ + 1)))`.
  obtain ⟨h, hh_pos, hh_half, hh_contr⟩ : ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 2 ∧
      4 * C_E * (K₁ * h) ≤ 1 / 4 := by
    refine ⟨min (1 / 2) (1 / (16 * C_E * (K₁ + 1))), by positivity, min_le_left _ _, ?_⟩
    have hle : min (1 / 2) (1 / (16 * C_E * (K₁ + 1))) ≤ 1 / (16 * C_E * (K₁ + 1)) := min_le_right _ _
    have h1 : 4 * C_E * (K₁ * min (1 / 2) (1 / (16 * C_E * (K₁ + 1)))) ≤
        4 * C_E * (K₁ * (1 / (16 * C_E * (K₁ + 1)))) := by gcongr
    have h2 : 4 * C_E * (K₁ * (1 / (16 * C_E * (K₁ + 1)))) ≤ 1 / 4 := by
      have hpos : 0 < 16 * C_E * (K₁ + 1) := by positivity
      have heq : 4 * C_E * (K₁ * (1 / (16 * C_E * (K₁ + 1)))) =
          (4 * C_E * K₁) / (16 * C_E * (K₁ + 1)) := by ring
      rw [heq, div_le_iff₀ hpos]
      nlinarith
    exact h1.trans h2
  -- Choose threshold `target > 0` for `Δ(r) / r` and radius `r > 0`.
  obtain ⟨target, htarget_pos, ht_one, ht_contr, ht_rad, ht_side⟩ :
      ∃ target : ℝ, 0 < target ∧ target ≤ 1 ∧
        8 * C_E * K₁ * target ≤ 1 / 8 ∧
        8 * C_E * (K₁ * target) ≤ h / 2 ∧
        (8 * C_E * K₁ + 2) * (K₁ * target) ≤ s0 / 8 := by
    refine ⟨min (min 1 (1 / (64 * C_E * (K₁ + 1))))
                (min (h / (16 * C_E * (K₁ + 1)))
                     (s0 / (8 * (8 * C_E * K₁ + 2) * (K₁ + 1)))),
      by positivity,
      le_trans (min_le_left _ _) (min_le_left _ _), ?_, ?_, ?_⟩
    · have hle : min (min 1 (1 / (64 * C_E * (K₁ + 1))))
          (min (h / (16 * C_E * (K₁ + 1))) (s0 / (8 * (8 * C_E * K₁ + 2) * (K₁ + 1)))) ≤
          1 / (64 * C_E * (K₁ + 1)) :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      have hpos : 0 < 64 * C_E * (K₁ + 1) := by positivity
      have hmul := (le_div_iff₀ hpos).1 hle
      nlinarith
    · have hle : min (min 1 (1 / (64 * C_E * (K₁ + 1))))
          (min (h / (16 * C_E * (K₁ + 1))) (s0 / (8 * (8 * C_E * K₁ + 2) * (K₁ + 1)))) ≤
          h / (16 * C_E * (K₁ + 1)) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hpos : 0 < 16 * C_E * (K₁ + 1) := by positivity
      have hmul := (le_div_iff₀ hpos).1 hle
      nlinarith
    · have hle : min (min 1 (1 / (64 * C_E * (K₁ + 1))))
          (min (h / (16 * C_E * (K₁ + 1))) (s0 / (8 * (8 * C_E * K₁ + 2) * (K₁ + 1)))) ≤
          s0 / (8 * (8 * C_E * K₁ + 2) * (K₁ + 1)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hpos : 0 < 8 * (8 * C_E * K₁ + 2) * (K₁ + 1) := by positivity
      have hmul := (le_div_iff₀ hpos).1 hle
      nlinarith
  have hev_gap := (Metric.tendsto_nhdsWithin_nhds.1 hgap) target htarget_pos
  obtain ⟨δ_gap, hδ_gap_pos, hδ_gap⟩ := hev_gap
  have hg_hi_pos : 0 < g (θ₀ + 4 * Real.pi) := hg_pos (θ₀ + 4 * Real.pi) (by linarith [Real.pi_pos])
  obtain ⟨r, hr_pos, hr_Rdom, hr_gap, hr_g, hr_contr, hr_rad, hr_side, hr_ε⟩ :
      ∃ r : ℝ, 0 < r ∧
        2 * r ≤ R_dom ∧
        r < δ_gap ∧
        r < g (θ₀ + 4 * Real.pi) ∧
        4 * C_E * (8 * K₂ * r) ≤ 1 / 8 ∧
        8 * C_E * (4 * K₂ * r) ≤ h / 2 ∧
        (8 * C_E * K₁ + 2) * (4 * K₂ * r) ≤ s0 / 8 ∧
        r * (3 / 2 * s0) < ε := by
    let B : ℝ := min
      (min (min (R_dom / 2) (δ_gap / 2))
           (min (g (θ₀ + 4 * Real.pi) / 2) (1 / (256 * C_E * (K₂ + 1)))))
      (min (min (h / (64 * C_E * (K₂ + 1))) (s0 / (32 * (8 * C_E * K₁ + 2) * (K₂ + 1))))
           (ε / (2 * s0)))
    have hB_pos : 0 < B := by positivity
    refine ⟨B, hB_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : B ≤ R_dom / 2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith
    · have : B ≤ δ_gap / 2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith
    · have : B ≤ g (θ₀ + 4 * Real.pi) / 2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    · have hle : B ≤ 1 / (256 * C_E * (K₂ + 1)) :=
        le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have hmul := (le_div_iff₀ (by positivity : 0 < 256 * C_E * (K₂ + 1))).1 hle
      nlinarith
    · have hle : B ≤ h / (64 * C_E * (K₂ + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      have hmul := (le_div_iff₀ (by positivity : 0 < 64 * C_E * (K₂ + 1))).1 hle
      nlinarith
    · have hle : B ≤ s0 / (32 * (8 * C_E * K₁ + 2) * (K₂ + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      have hmul := (le_div_iff₀ (by positivity : 0 < 32 * (8 * C_E * K₁ + 2) * (K₂ + 1))).1 hle
      nlinarith
    · have hle : B ≤ ε / (2 * s0) := le_trans (min_le_right _ _) (min_le_right _ _)
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * s0)).1 hle
      nlinarith
  set Δ : ℝ := coilGap g g' θ₀ r
  have hΔ_nonneg : 0 ≤ Δ := coilGap_nonneg _ _ _ _
  have hΔ_div_le : Δ / r ≤ target := by
    have hlt := hδ_gap hr_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_gap)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hΔ_nonneg (le_of_lt hr_pos))] at hlt
    exact le_of_lt hlt
  have hΔ_le_r : Δ ≤ r := by
    have : Δ / r ≤ 1 := hΔ_div_le.trans ht_one
    exact (div_le_one hr_pos).1 this
  -- Pick 4 coil points `θStar k ≡ θE k (mod 2π)` at radius `r`.
  have hcoils : ∀ k : Fin 4,
      ∃ (θStar : ℝ) (m : ℤ),
        θStar = θE k + (m : ℝ) * (2 * Real.pi) ∧
        θ₀ + 2 * Real.pi ≤ θStar ∧
        ∀ δ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          θ₀ ≤ θStar + δ ∧ |g (θStar + δ) - r| ≤ Δ ∧ |g' (θStar + δ)| ≤ Δ :=
    fun k => exists_coil_point hg_deriv hg_anti hg_tendsto hg'_anti hr_pos hr_g (θE k)
  choose θStar mInt hmInt _ hcoil_prop using hcoils
  let Ck : Fin 4 → ℝ → Pt := fun k s => r⁻¹ • Φ (g (θStar k + s) • e_r (θE k + s))
  set η : ℝ := 4 * K₂ * r + K₁ * (Δ / r)
  set lam : ℝ := 8 * K₂ * r + K₁ * (2 * (Δ / r) + h)
  have hCk_arc : ∀ k : Fin 4,
      ‖Ck k 0 - QE k‖ ≤ η ∧
      ∀ s₁ ∈ Set.Icc (-h) h, ∀ s₂ ∈ Set.Icc (-h) h,
        ‖(Ck k s₁ - QE k - s₁ • uE k) - (Ck k s₂ - QE k - s₂ • uE k)‖ ≤ lam * |s₁ - s₂| :=
    fun k => spiral_arc_error_and_lipschitz_caseA hK₁_nonneg hK₂_nonneg hΦ_zero hΦ hK₁ hK₂
      hg_deriv hg_pos hr_pos hΔ_nonneg hΔ_le_r (le_of_lt hh_pos) hh_half hr_Rdom (hcoil_prop k)
  have h_contr : 4 * C_E * lam ≤ 1 / 2 := by
    have hΔt : 4 * C_E * (K₁ * (2 * (Δ / r))) ≤ 1 / 8 := by
      calc 4 * C_E * (K₁ * (2 * (Δ / r))) = 8 * C_E * K₁ * (Δ / r) := by ring
        _ ≤ 8 * C_E * K₁ * target := mul_le_mul_of_nonneg_left hΔ_div_le (by positivity)
        _ ≤ 1 / 8 := ht_contr
    have hexp : 4 * C_E * lam = 4 * C_E * (8 * K₂ * r) + 4 * C_E * (K₁ * (2 * (Δ / r))) + 4 * C_E * (K₁ * h) := by
      dsimp only [lam]; ring
    linarith
  have h_rad : 8 * C_E * η ≤ h := by
    have hΔr : 8 * C_E * (K₁ * (Δ / r)) ≤ h / 2 := by
      calc 8 * C_E * (K₁ * (Δ / r)) ≤ 8 * C_E * (K₁ * target) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ_div_le hK₁_nonneg) (by positivity)
        _ ≤ h / 2 := ht_rad
    have hexp : 8 * C_E * η = 8 * C_E * (4 * K₂ * r) + 8 * C_E * (K₁ * (Δ / r)) := by
      dsimp only [η]; ring
    linarith
  obtain ⟨sStar, hs_norm, hF_sol, _⟩ := lemma_transverse_contraction
    QE uE hQE_sq L_equiv (L_op_equiv_toCLM uE hdet_nz)
    (C_L := C_E) (h := h) (η := η) (lam := lam)
    (le_of_lt hCE_pos) hCE (by positivity) (by positivity) Ck
    (fun k => (hCk_arc k).1) (fun k => (hCk_arc k).2) h_contr h_rad
  let θ_sol : Fin 4 → ℝ := fun k => θStar k + sStar k
  have hs_le_h : ∀ k, |sStar k| ≤ h := fun k =>
    ((norm_vec4_le_iff (by positivity : 0 ≤ 8 * C_E * η)).1 hs_norm k).trans h_rad
  have hθ_ge : ∀ k, θ₀ ≤ θ_sol k := by
    intro k
    have hs_half : sStar k ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
      abs_le.1 ((hs_le_h k).trans hh_half)
    exact (hcoil_prop k _ hs_half).1
  let Q_sol : Quad := fun k => Φ (g (θ_sol k) • e_r (θ_sol k))
  have hQ_eq : Q_sol = r • (fun k => Ck k (sStar k)) := by
    funext k
    have her_eq : e_r (θ_sol k) = e_r (θE k + sStar k) := by
      have harg : θ_sol k = (θE k + sStar k) + (mInt k : ℝ) * (2 * Real.pi) := by
        dsimp only [θ_sol]; rw [hmInt k]; ring
      rw [harg]
      apply Prod.ext
      · exact Real.cos_add_int_mul_two_pi _ _
      · exact Real.sin_add_int_mul_two_pi _ _
    dsimp only [Q_sol, Ck, Pi.smul_apply]
    rw [her_eq, smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
  have hFQ : F Q_sol = 0 := by
    rw [hQ_eq, map_smul, hF_sol, smul_zero]
  have hshift_k : ∀ k, ‖Ck k (sStar k) - QE k‖ ≤ s0 / 4 := by
    intro k
    have hsplit : Ck k (sStar k) - QE k =
        sStar k • uE k + ((Ck k (sStar k) - QE k - sStar k • uE k) -
          (Ck k 0 - QE k - (0 : ℝ) • uE k)) + (Ck k 0 - QE k) := by
      simp only [zero_smul, sub_zero]; abel
    rw [hsplit]
    have hsk_ρ : |sStar k| ≤ 8 * C_E * η :=
      (norm_vec4_le_iff (by positivity : 0 ≤ 8 * C_E * η)).1 hs_norm k
    have hu_k : ‖uE k‖ ≤ K₁ := (norm_le_pi_norm uE k).trans huE_norm
    have h1 : ‖sStar k • uE k‖ ≤ K₁ * (8 * C_E * η) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |sStar k| * ‖uE k‖ ≤ (8 * C_E * η) * K₁ :=
            mul_le_mul hsk_ρ hu_k (norm_nonneg _) (by positivity)
        _ = K₁ * (8 * C_E * η) := mul_comm _ _
    have h2 : ‖(Ck k (sStar k) - QE k - sStar k • uE k) - (Ck k 0 - QE k - (0 : ℝ) • uE k)‖ ≤ η := by
      have hs_mem : sStar k ∈ Set.Icc (-h) h := abs_le.1 (hs_le_h k)
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-h) h := ⟨by linarith [hh_pos], by linarith [hh_pos]⟩
      have hlip := (hCk_arc k).2 (sStar k) hs_mem 0 h0_mem
      rw [sub_zero] at hlip
      calc ‖(Ck k (sStar k) - QE k - sStar k • uE k) - (Ck k 0 - QE k - (0 : ℝ) • uE k)‖
          ≤ lam * |sStar k| := hlip
        _ ≤ lam * (8 * C_E * η) := mul_le_mul_of_nonneg_left hsk_ρ (by positivity)
        _ = (4 * C_E * lam) * (2 * η) := by ring
        _ ≤ (1 / 2 : ℝ) * (2 * η) := mul_le_mul_of_nonneg_right h_contr (by positivity)
        _ = η := by ring
    have h3 : ‖Ck k 0 - QE k‖ ≤ η := (hCk_arc k).1
    have htri := (norm_add_le (sStar k • uE k + ((Ck k (sStar k) - QE k - sStar k • uE k) -
        (Ck k 0 - QE k - (0 : ℝ) • uE k))) (Ck k 0 - QE k)).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hη_side : (8 * C_E * K₁ + 2) * η ≤ s0 / 4 := by
      have hΔs : (8 * C_E * K₁ + 2) * (K₁ * (Δ / r)) ≤ s0 / 8 := by
        calc (8 * C_E * K₁ + 2) * (K₁ * (Δ / r))
            ≤ (8 * C_E * K₁ + 2) * (K₁ * target) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ_div_le hK₁_nonneg) (by positivity)
          _ ≤ s0 / 8 := ht_side
      have hexp : (8 * C_E * K₁ + 2) * η =
          (8 * C_E * K₁ + 2) * (4 * K₂ * r) + (8 * C_E * K₁ + 2) * (K₁ * (Δ / r)) := by
        dsimp only [η]; ring
      linarith
    have hcomb : K₁ * (8 * C_E * η) + η + η = (8 * C_E * K₁ + 2) * η := by ring
    linarith
  have hC_side_lo : s0 / 2 ≤ ‖Ck 1 (sStar 1) - Ck 0 (sStar 0)‖ := by
    have htri : ‖QE 1 - QE 0‖ ≤
        ‖Ck 1 (sStar 1) - Ck 0 (sStar 0)‖ + ‖Ck 1 (sStar 1) - QE 1‖ + ‖Ck 0 (sStar 0) - QE 0‖ := by
      have hid : QE 1 - QE 0 =
          (Ck 1 (sStar 1) - Ck 0 (sStar 0)) - (Ck 1 (sStar 1) - QE 1) + (Ck 0 (sStar 0) - QE 0) := by abel
      rw [hid]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith [hshift_k 0, hshift_k 1]
  have hC_side_hi : ‖Ck 1 (sStar 1) - Ck 0 (sStar 0)‖ ≤ 3 / 2 * s0 := by
    have htri : ‖Ck 1 (sStar 1) - Ck 0 (sStar 0)‖ ≤
        ‖QE 1 - QE 0‖ + ‖Ck 1 (sStar 1) - QE 1‖ + ‖Ck 0 (sStar 0) - QE 0‖ := by
      have hid : Ck 1 (sStar 1) - Ck 0 (sStar 0) =
          (QE 1 - QE 0) + (Ck 1 (sStar 1) - QE 1) - (Ck 0 (sStar 0) - QE 0) := by abel
      rw [hid]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [hshift_k 0, hshift_k 1]
  have hQ_side_eq : ‖Q_sol 1 - Q_sol 0‖ = r * ‖Ck 1 (sStar 1) - Ck 0 (sStar 0)‖ := by
    have h1 : Q_sol 1 - Q_sol 0 = r • (Ck 1 (sStar 1) - Ck 0 (sStar 0)) := by
      rw [hQ_eq]; simp [smul_sub]
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
  refine ⟨θ_sol, hθ_ge, hFQ, ?_, ?_⟩
  · change 0 < ‖Q_sol 1 - Q_sol 0‖
    rw [hQ_side_eq]
    have : 0 < r * (s0 / 2) := by positivity
    nlinarith
  · change ‖Q_sol 1 - Q_sol 0‖ < ε
    rw [hQ_side_eq]
    have hle : r * ‖Ck 1 (sStar 1) - Ck 0 (sStar 0)‖ ≤ r * (3 / 2 * s0) :=
      mul_le_mul_of_nonneg_left hC_side_hi (le_of_lt hr_pos)
    linarith

/-- Infinite-set corollary of Theorem 4.1 (Case A): any warped spiral satisfying the Case A
hypotheses contains infinitely many pairwise distinct non-degenerate inscribed squares. -/
theorem theorem_boss2_infinite_squares_caseA
    {Φ : Pt → Pt} {dΦ : Pt → (Pt →L[ℝ] Pt)}
    {R_dom K₁ K₂ : ℝ} (hR_dom : 0 < R_dom) (hK₁_nonneg : 0 ≤ K₁) (hK₂_nonneg : 0 ≤ K₂)
    (hΦ_zero : Φ 0 = 0)
    (hΦ : ∀ p, HasFDerivAt Φ (dΦ p) p)
    (hK₁ : ∀ p ∈ disk R_dom, ‖dΦ p‖ ≤ K₁)
    (hK₂ : ∀ p ∈ disk R_dom, ∀ q ∈ disk R_dom, ‖dΦ p - dΦ q‖ ≤ K₂ * ‖p - q‖)
    (hdetA : (dΦ 0 (1, 0)).1 * (dΦ 0 (0, 1)).2 - (dΦ 0 (1, 0)).2 * (dΦ 0 (0, 1)).1 ≠ 0)
    (hnot_sim : ¬ ∃ c : ℝ, 0 < c ∧ ∀ v : Pt, euclNorm (dΦ 0 v) = c * euclNorm v)
    {g g' : ℝ → ℝ} {θ₀ : ℝ}
    (hg_deriv : ∀ θ ≥ θ₀, HasDerivAt g (g' θ) θ)
    (hg_pos : ∀ θ ≥ θ₀, 0 < g θ)
    (hg_anti : StrictAntiOn g (Set.Ici θ₀))
    (hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0))
    (hg'_anti : AntitoneOn (fun θ => |g' θ|) (Set.Ici θ₀))
    (hgap : Filter.Tendsto (fun r => coilGap g g' θ₀ r / r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Set.Infinite { Q : Quad | (∀ k, ∃ θ ≥ θ₀, Q k = Φ (g θ • e_r θ)) ∧ IsNondegSquare Q } := by
  set S : Set Quad := { Q : Quad | (∀ k, ∃ θ ≥ θ₀, Q k = Φ (g θ • e_r θ)) ∧ IsNondegSquare Q }
  intro hfin
  by_cases hne : S.Nonempty
  · have hfin_img : ((fun Q : Quad => ‖Q 1 - Q 0‖) '' S).Finite := hfin.image _
    have hne_img : ((fun Q : Quad => ‖Q 1 - Q 0‖) '' S).Nonempty := hne.image _
    obtain ⟨m, hm_mem, hm_min⟩ := hfin_img.exists_minimal (α := ℝ) hne_img
    rcases hm_mem with ⟨Qm, hQmS, rfl⟩
    have hm_pos : 0 < ‖Qm 1 - Qm 0‖ := norm_pos_iff.2 (sub_ne_zero.2 hQmS.2.2.symm)
    obtain ⟨θ, hθ, hFQ, hpos, hlt⟩ := theorem_boss2_spiral_caseA hR_dom hK₁_nonneg hK₂_nonneg
      hΦ_zero hΦ hK₁ hK₂ hdetA hnot_sim hg_deriv hg_pos hg_anti hg_tendsto hg'_anti hgap
      ‖Qm 1 - Qm 0‖ hm_pos
    let Qnew : Quad := fun k => Φ (g (θ k) • e_r (θ k))
    have hQnewS : Qnew ∈ S :=
      ⟨fun k => ⟨θ k, hθ k, rfl⟩, hFQ, fun heq => by
        have : ‖Qnew 1 - Qnew 0‖ = 0 := by simp [heq]
        linarith⟩
    have hnotlt : ¬ ‖Qnew 1 - Qnew 0‖ < ‖Qm 1 - Qm 0‖ := by
      intro hlt'
      have hle := hm_min ⟨Qnew, hQnewS, rfl⟩ (le_of_lt hlt')
      linarith
    exact hnotlt hlt
  · obtain ⟨θ, hθ, hFQ, hpos, _⟩ := theorem_boss2_spiral_caseA hR_dom hK₁_nonneg hK₂_nonneg
      hΦ_zero hΦ hK₁ hK₂ hdetA hnot_sim hg_deriv hg_pos hg_anti hg_tendsto hg'_anti hgap
      1 zero_lt_one
    let Qnew : Quad := fun k => Φ (g (θ k) • e_r (θ k))
    have hQnewS : Qnew ∈ S :=
      ⟨fun k => ⟨θ k, hθ k, rfl⟩, hFQ, fun heq => by
        have : ‖Qnew 1 - Qnew 0‖ = 0 := by simp [heq]
        linarith⟩
    exact hne ⟨Qnew, hQnewS⟩

/-! ## Explicit Verification of Corollary 4.2 (Logarithmic Double Spiral Boss #2) -/

/-- Area-preserving symmetry killer `Φ(x, y) = (u, y + (3/20) u²)` where `u = x + (1/5) y²`. -/
noncomputable def boss2Phi (p : Pt) : Pt :=
  let u := p.1 + (1 / 5 : ℝ) * p.2 ^ 2
  (u, p.2 + (3 / 20 : ℝ) * u ^ 2)

/-- Exact polynomial inverse `Φ⁻¹(u, v) = (u - (1/5) y², y)` where `y = v - (3/20) u²`. -/
noncomputable def boss2PhiInv (q : Pt) : Pt :=
  let y := q.2 - (3 / 20 : ℝ) * q.1 ^ 2
  (q.1 - (1 / 5 : ℝ) * y ^ 2, y)

/-- Explicit Jacobian `dΦ_p` of `boss2Phi`. -/
noncomputable def boss2DPhi_lin (p : Pt) : Pt →ₗ[ℝ] Pt :=
  let u := p.1 + (1 / 5 : ℝ) * p.2 ^ 2
  { toFun := fun v =>
      let du := v.1 + (2 / 5 : ℝ) * p.2 * v.2
      (du, v.2 + (3 / 10 : ℝ) * u * du)
    map_add' := fun v w => by apply Prod.ext <;> simp <;> ring
    map_smul' := fun c v => by apply Prod.ext <;> simp <;> ring }

noncomputable def boss2DPhi (p : Pt) : Pt →L[ℝ] Pt :=
  (boss2DPhi_lin p).mkContinuous
    (max (1 + (2 / 5 : ℝ) * |p.2|)
         (1 + (3 / 10 : ℝ) * |p.1 + (1 / 5 : ℝ) * p.2 ^ 2| * (1 + (2 / 5 : ℝ) * |p.2|))) (by
    intro v
    set u := p.1 + (1 / 5 : ℝ) * p.2 ^ 2
    set M₁ := 1 + (2 / 5 : ℝ) * |p.2|
    set M₂ := 1 + (3 / 10 : ℝ) * |u| * M₁
    have hv1 : |v.1| ≤ ‖v‖ := abs_fst_le_norm v
    have hv2 : |v.2| ≤ ‖v‖ := abs_snd_le_norm v
    have hdu : |v.1 + (2 / 5 : ℝ) * p.2 * v.2| ≤ M₁ * ‖v‖ := by
      calc |v.1 + (2 / 5 : ℝ) * p.2 * v.2|
          ≤ |v.1| + |(2 / 5 : ℝ) * p.2 * v.2| := abs_add_le _ _
        _ = |v.1| + (2 / 5 : ℝ) * |p.2| * |v.2| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
        _ ≤ ‖v‖ + (2 / 5 : ℝ) * |p.2| * ‖v‖ := by nlinarith [abs_nonneg p.2]
        _ = M₁ * ‖v‖ := by dsimp [M₁]; ring
    have hdv : |v.2 + (3 / 10 : ℝ) * u * (v.1 + (2 / 5 : ℝ) * p.2 * v.2)| ≤ M₂ * ‖v‖ := by
      calc |v.2 + (3 / 10 : ℝ) * u * (v.1 + (2 / 5 : ℝ) * p.2 * v.2)|
          ≤ |v.2| + |(3 / 10 : ℝ) * u * (v.1 + (2 / 5 : ℝ) * p.2 * v.2)| := abs_add_le _ _
        _ = |v.2| + (3 / 10 : ℝ) * |u| * |v.1 + (2 / 5 : ℝ) * p.2 * v.2| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)]
        _ ≤ ‖v‖ + (3 / 10 : ℝ) * |u| * (M₁ * ‖v‖) := by
            have : 0 ≤ (3 / 10 : ℝ) * |u| := by positivity
            nlinarith
        _ = M₂ * ‖v‖ := by dsimp [M₂]; ring
    rw [norm_pt_eq]
    refine max_le ?_ ?_
    · exact hdu.trans (mul_le_mul_of_nonneg_right (le_max_left M₁ M₂) (norm_nonneg v))
    · exact hdv.trans (mul_le_mul_of_nonneg_right (le_max_right M₁ M₂) (norm_nonneg v)))

lemma boss2Phi_rightInv (q : Pt) : boss2Phi (boss2PhiInv q) = q := by
  apply Prod.ext <;> simp [boss2Phi, boss2PhiInv]

lemma boss2PhiInv_zero : boss2PhiInv 0 = 0 := by
  apply Prod.ext <;> simp [boss2PhiInv]

lemma hasFDerivAt_boss2Phi (p : Pt) : HasFDerivAt boss2Phi (boss2DPhi p) p := by
  have h1 : HasFDerivAt (fun x : Pt => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Pt => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  set u := p.1 + (1 / 5 : ℝ) * p.2 ^ 2
  set duCLM : Pt →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ + ((2 / 5 : ℝ) * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hu : HasFDerivAt (fun x : Pt => x.1 + (1 / 5 : ℝ) * x.2 ^ 2) duCLM p := by
    have hsq := h2.pow 2
    have hmul := hsq.const_mul (1 / 5 : ℝ)
    have hadd := h1.add hmul
    have hclm : ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / 5 : ℝ) • (((2 : ℕ) • p.2 ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) = duCLM := by
      apply ContinuousLinearMap.ext; intro v
      simp [duCLM]; ring
    rw [hclm] at hadd
    exact hadd
  set dvCLM : Pt →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ + ((3 / 10 : ℝ) * u) • duCLM
  have hv : HasFDerivAt (fun x : Pt => x.2 + (3 / 20 : ℝ) * (x.1 + (1 / 5 : ℝ) * x.2 ^ 2) ^ 2) dvCLM p := by
    have hsq := hu.pow 2
    have hmul := hsq.const_mul (3 / 20 : ℝ)
    have hadd := h2.add hmul
    have hclm : ContinuousLinearMap.snd ℝ ℝ ℝ +
        (3 / 20 : ℝ) • (((2 : ℕ) • (p.1 + (1 / 5 : ℝ) * p.2 ^ 2) ^ (2 - 1)) • duCLM) = dvCLM := by
      apply ContinuousLinearMap.ext; intro v
      simp [dvCLM, u]; ring
    rw [hclm] at hadd
    exact hadd
  have hprod := hu.prodMk hv
  have hclm : duCLM.prod dvCLM = boss2DPhi p := by
    apply ContinuousLinearMap.ext; intro v
    apply Prod.ext
    · change v.1 + (2 / 5 : ℝ) * p.2 * v.2 = v.1 + (2 / 5 : ℝ) * p.2 * v.2; rfl
    · change v.2 + (3 / 10 : ℝ) * u * (v.1 + (2 / 5 : ℝ) * p.2 * v.2) =
        v.2 + (3 / 10 : ℝ) * u * (v.1 + (2 / 5 : ℝ) * p.2 * v.2); rfl
  rw [hclm] at hprod
  exact hprod

lemma hasFDerivAt_boss2PhiInv_zero : HasFDerivAt boss2PhiInv (ContinuousLinearMap.id ℝ Pt) 0 := by
  have h1 : HasFDerivAt (fun q : Pt => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Pt => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hy : HasFDerivAt (fun q : Pt => q.2 - (3 / 20 : ℝ) * q.1 ^ 2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
    have hsub := h2.sub ((h1.pow 2).const_mul (3 / 20 : ℝ))
    have hclm : ContinuousLinearMap.snd ℝ ℝ ℝ -
        (3 / 20 : ℝ) • (((2 : ℕ) • ((0 : Pt).1) ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
        ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro v; simp
    rw [hclm] at hsub
    exact hsub
  have hx : HasFDerivAt (fun q : Pt => q.1 - (1 / 5 : ℝ) * (q.2 - (3 / 20 : ℝ) * q.1 ^ 2) ^ 2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
    have hsub := h1.sub ((hy.pow 2).const_mul (1 / 5 : ℝ))
    have hclm : ContinuousLinearMap.fst ℝ ℝ ℝ -
        (1 / 5 : ℝ) • (((2 : ℕ) • ((0 : Pt).2 - (3 / 20 : ℝ) * (0 : Pt).1 ^ 2) ^ (2 - 1)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) =
        ContinuousLinearMap.fst ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro v; simp
    rw [hclm] at hsub
    exact hsub
  have hprod := hx.prodMk hy
  have hclm : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) =
      ContinuousLinearMap.id ℝ Pt := by
    apply ContinuousLinearMap.ext; intro v; apply Prod.ext <;> rfl
  rw [hclm] at hprod
  exact hprod

lemma boss2DPhi_bounds_on_disk1 :
    (∀ p ∈ disk 1, ‖boss2DPhi p‖ ≤ 2) ∧
    (∀ p ∈ disk 1, ∀ q ∈ disk 1, ‖boss2DPhi p - boss2DPhi q‖ ≤ 5 * ‖p - q‖) := by
  have hcoord : ∀ p ∈ disk 1, |p.1| ≤ 1 ∧ |p.2| ≤ 1 := fun p hp => by
    have hnorm : ‖p‖ ≤ 1 := (norm_le_euclNorm p).trans ((mem_disk_iff_euclNorm zero_le_one).1 hp)
    exact ⟨(abs_fst_le_norm p).trans hnorm, (abs_snd_le_norm p).trans hnorm⟩
  constructor
  · intro p hp
    obtain ⟨hp1, hp2⟩ := hcoord p hp
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_)
    have hv1 : |v.1| ≤ ‖v‖ := abs_fst_le_norm v
    have hv2 : |v.2| ≤ ‖v‖ := abs_snd_le_norm v
    set u := p.1 + (1 / 5 : ℝ) * p.2 ^ 2
    have hu : |u| ≤ 6 / 5 := by
      have hsq : p.2 ^ 2 ≤ 1 := by
        rw [← sq_abs p.2]
        nlinarith [abs_nonneg p.2]
      have hnonneg : (0 : ℝ) ≤ (1 / 5 : ℝ) * p.2 ^ 2 := by positivity
      calc |p.1 + (1 / 5 : ℝ) * p.2 ^ 2| ≤ |p.1| + |(1 / 5 : ℝ) * p.2 ^ 2| := abs_add_le _ _
        _ = |p.1| + (1 / 5 : ℝ) * p.2 ^ 2 := by rw [abs_of_nonneg hnonneg]
        _ ≤ 1 + (1 / 5 : ℝ) * 1 := by linarith
        _ = 6 / 5 := by norm_num
    have hdu : |v.1 + (2 / 5 : ℝ) * p.2 * v.2| ≤ (7 / 5 : ℝ) * ‖v‖ := by
      have hmul : |p.2| * |v.2| ≤ 1 * ‖v‖ := mul_le_mul hp2 hv2 (abs_nonneg _) zero_le_one
      calc |v.1 + (2 / 5 : ℝ) * p.2 * v.2|
          ≤ |v.1| + (2 / 5 : ℝ) * |p.2| * |v.2| := by
            have := abs_add_le v.1 ((2 / 5 : ℝ) * p.2 * v.2)
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)] at this
            exact this
        _ ≤ ‖v‖ + (2 / 5 : ℝ) * (1 * ‖v‖) := by linarith
        _ = (7 / 5 : ℝ) * ‖v‖ := by ring
    have hdv : |v.2 + (3 / 10 : ℝ) * u * (v.1 + (2 / 5 : ℝ) * p.2 * v.2)| ≤ 2 * ‖v‖ := by
      calc |v.2 + (3 / 10 : ℝ) * u * (v.1 + (2 / 5 : ℝ) * p.2 * v.2)|
          ≤ |v.2| + (3 / 10 : ℝ) * |u| * |v.1 + (2 / 5 : ℝ) * p.2 * v.2| := by
            have := abs_add_le v.2 ((3 / 10 : ℝ) * u * (v.1 + (2 / 5 : ℝ) * p.2 * v.2))
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)] at this
            exact this
        _ ≤ ‖v‖ + (3 / 10 : ℝ) * (6 / 5) * ((7 / 5 : ℝ) * ‖v‖) := by
            have h1 : (3 / 10 : ℝ) * |u| * |v.1 + (2 / 5 : ℝ) * p.2 * v.2| ≤
                (3 / 10 : ℝ) * (6 / 5) * ((7 / 5 : ℝ) * ‖v‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hdu (abs_nonneg _) (by norm_num)
            linarith
        _ ≤ 2 * ‖v‖ := by nlinarith [norm_nonneg v]
    rw [norm_pt_eq]
    refine max_le ?_ hdv
    change |v.1 + (2 / 5 : ℝ) * p.2 * v.2| ≤ 2 * ‖v‖
    linarith [norm_nonneg v]
  · intro p hp q hq
    obtain ⟨hp1, hp2⟩ := hcoord p hp
    obtain ⟨hq1, hq2⟩ := hcoord q hq
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    have hv1 : |v.1| ≤ ‖v‖ := abs_fst_le_norm v
    have hv2 : |v.2| ≤ ‖v‖ := abs_snd_le_norm v
    have hd1 : |p.1 - q.1| ≤ ‖p - q‖ := abs_fst_le_norm (p - q)
    have hd2 : |p.2 - q.2| ≤ ‖p - q‖ := abs_snd_le_norm (p - q)
    set up := p.1 + (1 / 5 : ℝ) * p.2 ^ 2
    set uq := q.1 + (1 / 5 : ℝ) * q.2 ^ 2
    have hup : |up| ≤ 6 / 5 := by
      have hsq : p.2 ^ 2 ≤ 1 := by
        rw [← sq_abs p.2]
        nlinarith [abs_nonneg p.2]
      have hnonneg : (0 : ℝ) ≤ (1 / 5 : ℝ) * p.2 ^ 2 := by positivity
      calc |p.1 + (1 / 5 : ℝ) * p.2 ^ 2| ≤ |p.1| + |(1 / 5 : ℝ) * p.2 ^ 2| := abs_add_le _ _
        _ = |p.1| + (1 / 5 : ℝ) * p.2 ^ 2 := by rw [abs_of_nonneg hnonneg]
        _ ≤ 6 / 5 := by linarith
    have hu_diff : |up - uq| ≤ (7 / 5 : ℝ) * ‖p - q‖ := by
      have hid : up - uq = (p.1 - q.1) + (1 / 5 : ℝ) * (p.2 + q.2) * (p.2 - q.2) := by
        dsimp [up, uq]; ring
      rw [hid]
      have hsum : |p.2 + q.2| ≤ 2 := (abs_add_le p.2 q.2).trans (by linarith)
      calc |(p.1 - q.1) + (1 / 5 : ℝ) * (p.2 + q.2) * (p.2 - q.2)|
          ≤ |p.1 - q.1| + (1 / 5 : ℝ) * |p.2 + q.2| * |p.2 - q.2| := by
            have := abs_add_le (p.1 - q.1) ((1 / 5 : ℝ) * (p.2 + q.2) * (p.2 - q.2))
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at this
            exact this
        _ ≤ ‖p - q‖ + (1 / 5 : ℝ) * 2 * ‖p - q‖ := by
            have := mul_le_mul hsum hd2 (abs_nonneg _) (by norm_num)
            linarith
        _ = (7 / 5 : ℝ) * ‖p - q‖ := by ring
    have hduq : |v.1 + (2 / 5 : ℝ) * q.2 * v.2| ≤ (7 / 5 : ℝ) * ‖v‖ := by
      have hmul : |q.2| * |v.2| ≤ 1 * ‖v‖ := mul_le_mul hq2 hv2 (abs_nonneg _) zero_le_one
      calc |v.1 + (2 / 5 : ℝ) * q.2 * v.2|
          ≤ |v.1| + (2 / 5 : ℝ) * |q.2| * |v.2| := by
            have := abs_add_le v.1 ((2 / 5 : ℝ) * q.2 * v.2)
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)] at this
            exact this
        _ ≤ ‖v‖ + (2 / 5 : ℝ) * (1 * ‖v‖) := by linarith
        _ = (7 / 5 : ℝ) * ‖v‖ := by ring
    have hfst : |(boss2DPhi p v - boss2DPhi q v).1| ≤ 5 * ‖p - q‖ * ‖v‖ := by
      have hid : (boss2DPhi p v - boss2DPhi q v).1 = (2 / 5 : ℝ) * (p.2 - q.2) * v.2 := by
        change (v.1 + (2 / 5 : ℝ) * p.2 * v.2) - (v.1 + (2 / 5 : ℝ) * q.2 * v.2) = _
        ring
      rw [hid, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
      have := mul_le_mul hd2 hv2 (abs_nonneg _) (norm_nonneg _)
      nlinarith [norm_nonneg (p - q), norm_nonneg v]
    have hsnd : |(boss2DPhi p v - boss2DPhi q v).2| ≤ 5 * ‖p - q‖ * ‖v‖ := by
      have hid : (boss2DPhi p v - boss2DPhi q v).2 =
          (3 / 10 : ℝ) * (up - uq) * (v.1 + (2 / 5 : ℝ) * q.2 * v.2) +
          (3 / 10 : ℝ) * up * ((2 / 5 : ℝ) * (p.2 - q.2) * v.2) := by
        change (v.2 + (3 / 10 : ℝ) * up * (v.1 + (2 / 5 : ℝ) * p.2 * v.2)) -
               (v.2 + (3 / 10 : ℝ) * uq * (v.1 + (2 / 5 : ℝ) * q.2 * v.2)) = _
        ring
      rw [hid]
      have ht1 : |(3 / 10 : ℝ) * (up - uq) * (v.1 + (2 / 5 : ℝ) * q.2 * v.2)| ≤
          (3 / 10 : ℝ) * ((7 / 5 : ℝ) * ‖p - q‖) * ((7 / 5 : ℝ) * ‖v‖) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)]
        have := mul_le_mul hu_diff hduq (abs_nonneg _) (by positivity)
        nlinarith
      have ht2 : |(3 / 10 : ℝ) * up * ((2 / 5 : ℝ) * (p.2 - q.2) * v.2)| ≤
          (3 / 10 : ℝ) * (6 / 5) * ((2 / 5 : ℝ) * ‖p - q‖ * ‖v‖) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10),
            abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
        have h1 : |p.2 - q.2| * |v.2| ≤ ‖p - q‖ * ‖v‖ := mul_le_mul hd2 hv2 (abs_nonneg _) (norm_nonneg _)
        have h2 : |up| * ((2 / 5 : ℝ) * (|p.2 - q.2| * |v.2|)) ≤
            (6 / 5 : ℝ) * ((2 / 5 : ℝ) * (‖p - q‖ * ‖v‖)) :=
          mul_le_mul hup (by linarith) (by positivity) (by norm_num)
        nlinarith
      calc |(3 / 10 : ℝ) * (up - uq) * (v.1 + (2 / 5 : ℝ) * q.2 * v.2) +
              (3 / 10 : ℝ) * up * ((2 / 5 : ℝ) * (p.2 - q.2) * v.2)|
          ≤ |(3 / 10 : ℝ) * (up - uq) * (v.1 + (2 / 5 : ℝ) * q.2 * v.2)| +
            |(3 / 10 : ℝ) * up * ((2 / 5 : ℝ) * (p.2 - q.2) * v.2)| := abs_add_le _ _
        _ ≤ 5 * ‖p - q‖ * ‖v‖ := by nlinarith [norm_nonneg (p - q), norm_nonneg v]
    rw [sub_apply, norm_pt_eq]
    exact max_le hfst hsnd

/-- Reference integer square `Q₀ = {(2,1), (1,2), (0,1), (1,0)}` (all vertices nonzero). -/
def boss2Q0 : Quad := ![(2, 1), (1, 2), (0, 1), (1, 0)]

lemma boss2Q0_isNondegSquare : IsNondegSquare boss2Q0 := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> simp [F_apply, F_fun, boss2Q0] <;> norm_num
  · intro h
    have h1 := congrArg Prod.fst h
    simp [boss2Q0] at h1

lemma boss2Q0_ne_zero (k : Fin 4) : boss2Q0 k ≠ 0 := by
  fin_cases k <;> intro h <;> simp [boss2Q0] at h

/-- **Exact Linear Coefficient `c₁ = -7 / 10` in Corollary 4.2**:
For `boss2Phi` and `boss2Q0 = {(2,1),(1,2),(0,1),(1,0)}`, the pushed-forward concentric-coil
determinant satisfies `det L(r) / r → -7 / 10` as `r → 0⁺`. -/
theorem boss2_det_asymptotic :
    Filter.Tendsto
      (fun r : ℝ =>
        (squareMatrix (fun k =>
          boss2DPhi (boss2PhiInv (r • boss2Q0 k))
            (e_θ (argPt (boss2PhiInv (r • boss2Q0 k)))))).det / r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-7 / 10 : ℝ)) := by
  -- Define pure-polynomial unnormalized vectors `v r k = dΦ_{w_k(r)}(rot90(w_k(r) / r))`.
  let wDiv (r : ℝ) (k : Fin 4) : Pt :=
    let q := boss2Q0 k
    let yDiv := q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2
    (q.1 - (1 / 5 : ℝ) * r * yDiv ^ 2, yDiv)
  let v (r : ℝ) (k : Fin 4) : Pt :=
    boss2DPhi (r • wDiv r k) (rot90 (wDiv r k))
  have hw_eq : ∀ (r : ℝ) (k : Fin 4), boss2PhiInv (r • boss2Q0 k) = r • wDiv r k := by
    intro r k
    apply Prod.ext <;> simp [boss2PhiInv, wDiv] <;> ring
  -- Helper: derivatives of `(v · k).1` and `(v · k).2` at `r = 0` for any vertex `k`.
  have hv_deriv : ∀ k : Fin 4,
      let q := boss2Q0 k
      HasDerivAt (fun r => (v r k).1) ((3 / 20 : ℝ) * q.1 ^ 2 + (2 / 5 : ℝ) * q.2 * q.1) 0 ∧
      HasDerivAt (fun r => (v r k).2) (-(1 / 5 : ℝ) * q.2 ^ 2 - (3 / 10 : ℝ) * q.1 * q.2) 0 := by
    intro k
    set q := boss2Q0 k
    have hy : HasDerivAt (fun r : ℝ => q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2)
        (-(3 / 20 : ℝ) * q.1 ^ 2) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => (3 / 20 : ℝ) * r * q.1 ^ 2) ((3 / 20 : ℝ) * q.1 ^ 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (3 / 20 : ℝ)).mul_const (q.1 ^ 2)
      simpa using h1.const_sub q.2
    have hx : HasDerivAt
        (fun r : ℝ => q.1 - (1 / 5 : ℝ) * r * (q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2) ^ 2)
        (-(1 / 5 : ℝ) * q.2 ^ 2) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => (1 / 5 : ℝ) * r) (1 / 5 : ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 5 : ℝ)
      have h2 := hy.pow 2
      have hmul := h1.mul h2
      have hsub := hmul.const_sub q.1
      convert hsub using 1
      simp only [Pi.pow_apply]
      ring
    -- Explicit formulas for `(v r k).1` and `(v r k).2`.
    have hv1_eq : (fun r => (v r k).1) = (fun r =>
        -(q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2) +
        ((2 / 5 : ℝ) * r) * ((q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2) *
          (q.1 - (1 / 5 : ℝ) * r * (q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2) ^ 2))) := by
      ext r
      change -(q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2) +
        (2 / 5 : ℝ) * (r * (q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2)) *
          (q.1 - (1 / 5 : ℝ) * r * (q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2) ^ 2) = _
      ring
    have hv1 : HasDerivAt (fun r => (v r k).1)
        ((3 / 20 : ℝ) * q.1 ^ 2 + (2 / 5 : ℝ) * q.2 * q.1) 0 := by
      rw [hv1_eq]
      have hlin : HasDerivAt (fun r : ℝ => (2 / 5 : ℝ) * r) (2 / 5 : ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 / 5 : ℝ)
      have hprod := hlin.mul (hy.mul hx)
      have htot := hy.neg.add hprod
      convert htot using 1
      simp only [Pi.mul_apply]
      ring
    have hv2_eq : (fun r => (v r k).2) = (fun r =>
        (q.1 - (1 / 5 : ℝ) * r * (q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2) ^ 2) +
        ((3 / 10 : ℝ) * q.1 * r) * (v r k).1) := by
      ext r
      have hu_simp : r * (q.1 - (1 / 5 : ℝ) * r * (q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2) ^ 2) +
          (1 / 5 : ℝ) * (r * (q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2)) ^ 2 = q.1 * r := by ring
      change (q.1 - (1 / 5 : ℝ) * r * (q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2) ^ 2) +
        (3 / 10 : ℝ) * (r * (q.1 - (1 / 5 : ℝ) * r * (q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2) ^ 2) +
          (1 / 5 : ℝ) * (r * (q.2 - (3 / 20 : ℝ) * r * q.1 ^ 2)) ^ 2) * (v r k).1 = _
      rw [hu_simp]
      ring
    have hv1_zero : (v 0 k).1 = -q.2 := by
      change -(q.2 - (3 / 20 : ℝ) * 0 * q.1 ^ 2) +
        (2 / 5 : ℝ) * (0 * (q.2 - (3 / 20 : ℝ) * 0 * q.1 ^ 2)) *
          (q.1 - (1 / 5 : ℝ) * 0 * (q.2 - (3 / 20 : ℝ) * 0 * q.1 ^ 2) ^ 2) = -q.2
      ring
    have hv2 : HasDerivAt (fun r => (v r k).2)
        (-(1 / 5 : ℝ) * q.2 ^ 2 - (3 / 10 : ℝ) * q.1 * q.2) 0 := by
      rw [hv2_eq]
      have hlin : HasDerivAt (fun r : ℝ => (3 / 10 : ℝ) * q.1 * r) ((3 / 10 : ℝ) * q.1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((3 / 10 : ℝ) * q.1)
      have htot := hx.add (hlin.mul hv1)
      convert htot using 1
      rw [hv1_zero]
      ring
    exact ⟨hv1, hv2⟩
  -- Values at `r = 0`.
  have hv0 : ∀ k : Fin 4, v 0 k = rot90 (boss2Q0 k) := by
    intro k
    apply Prod.ext <;> simp [v, boss2DPhi, boss2DPhi_lin, wDiv, rot90]
  have hdet_v_zero : (squareMatrix (v 0)).det = 0 := by
    have hv0_fun : v 0 = fun k => rot90 (boss2Q0 k) := funext hv0
    rw [hv0_fun]
    exact det_coil_eq_zero_of_isSquare boss2Q0 boss2Q0_isNondegSquare.1
  -- Differentiate `r ↦ (squareMatrix (v r)).det` at `0` using `det_squareMatrix_formula`!
  have hdet_v_deriv : HasDerivAt (fun r => (squareMatrix (v r)).det) (-7 / 2 : ℝ) 0 := by
    have hfun : (fun r => (squareMatrix (v r)).det) = (fun r =>
        ((v r 0).1 * (v r 2).2 - (v r 0).2 * (v r 2).1) *
          ((v r 1).1 * (v r 3).2 - (v r 1).2 * (v r 3).1) +
        ((v r 0).1 * (v r 2).1 - (v r 0).2 * (v r 2).2) *
          (-(v r 1).1 * (v r 3).2 - (v r 1).2 * (v r 3).1) +
        ((v r 0).1 * (v r 2).2 + (v r 0).2 * (v r 2).1) *
          ((v r 1).1 * (v r 3).1 - (v r 1).2 * (v r 3).2)) := by
      ext r; exact det_squareMatrix_formula (v r)
    rw [hfun]
    have hx0 := (hv_deriv 0).1
    have hy0 := (hv_deriv 0).2
    have hx1 := (hv_deriv 1).1
    have hy1 := (hv_deriv 1).2
    have hx2 := (hv_deriv 2).1
    have hy2 := (hv_deriv 2).2
    have hx3 := (hv_deriv 3).1
    have hy3 := (hv_deriv 3).2
    have hA := (hx0.mul hy2).sub (hy0.mul hx2)
    have hB := (hx1.mul hy3).sub (hy1.mul hx3)
    have hC := (hx0.mul hx2).sub (hy0.mul hy2)
    have hD := (hx1.neg.mul hy3).sub (hy1.mul hx3)
    have hE := (hx0.mul hy2).add (hy0.mul hx2)
    have hG := (hx1.mul hx3).sub (hy1.mul hy3)
    have htot := ((hA.mul hB).add (hC.mul hD)).add (hE.mul hG)
    convert htot using 1
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      hv0, rot90, boss2Q0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val]
    norm_num
  -- Hence `det (squareMatrix (v r)) / r → -7 / 2` as `r → 0⁺`.
  have hv_tendsto : Filter.Tendsto (fun r : ℝ => (squareMatrix (v r)).det / r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-7 / 2 : ℝ)) := by
    have hslope := hasDerivAt_iff_tendsto_slope.1 hdet_v_deriv
    have hmono : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
      nhdsWithin_mono 0 (fun x hx => ne_of_gt hx)
    have h1 := hslope.mono_left hmono
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [slope_def_field, hdet_v_zero]
  -- Continuity of `r ↦ euclNorm (wDiv r k)` at `r = 0` and product limit `5`.
  have hwDiv_cont : ∀ k : Fin 4, Continuous (fun r : ℝ => euclNorm (wDiv r k)) := by
    intro k
    unfold euclNorm
    refine Real.continuous_sqrt.comp ?_
    dsimp [wDiv]
    fun_prop
  have hprod_tendsto : Filter.Tendsto
      (fun r : ℝ => (euclNorm (wDiv r 0) * euclNorm (wDiv r 1) *
                     euclNorm (wDiv r 2) * euclNorm (wDiv r 3))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((5 : ℝ)⁻¹)) := by
    have hval0 : euclNorm (wDiv 0 0) = Real.sqrt 5 := by
      simp [euclNorm, wDiv, boss2Q0]; norm_num
    have hval1 : euclNorm (wDiv 0 1) = Real.sqrt 5 := by
      simp [euclNorm, wDiv, boss2Q0]; norm_num
    have hval2 : euclNorm (wDiv 0 2) = 1 := by
      simp [euclNorm, wDiv, boss2Q0]
    have hval3 : euclNorm (wDiv 0 3) = 1 := by
      simp [euclNorm, wDiv, boss2Q0]
    have hprod_val : euclNorm (wDiv 0 0) * euclNorm (wDiv 0 1) *
        euclNorm (wDiv 0 2) * euclNorm (wDiv 0 3) = 5 := by
      rw [hval0, hval1, hval2, hval3]
      have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      linarith
    have hcont_prod : Continuous (fun r : ℝ =>
        euclNorm (wDiv r 0) * euclNorm (wDiv r 1) *
        euclNorm (wDiv r 2) * euclNorm (wDiv r 3)) :=
      (((hwDiv_cont 0).mul (hwDiv_cont 1)).mul (hwDiv_cont 2)).mul (hwDiv_cont 3)
    have h1 := (hcont_prod.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [hprod_val] at h1
    exact h1.inv₀ (by norm_num)
  -- Relate `u r` to `v r` for small `r > 0` where `wDiv r k ≠ 0`.
  have hwDiv_nz_ev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ k : Fin 4, wDiv r k ≠ 0 := by
    have hopen : ∀ k : Fin 4, ∀ᶠ r in nhds (0 : ℝ), 0 < euclNorm (wDiv r k) := by
      intro k
      have hpos : 0 < euclNorm (wDiv 0 k) := by
        have : wDiv 0 k = boss2Q0 k := by apply Prod.ext <;> simp [wDiv]
        rw [this]
        exact euclNorm_pos_of_ne_zero (boss2Q0_ne_zero k)
      exact (hwDiv_cont k).continuousAt.eventually (Ioi_mem_nhds hpos)
    have hall : ∀ᶠ r in nhds (0 : ℝ), ∀ k : Fin 4, 0 < euclNorm (wDiv r k) := by
      rw [Filter.eventually_all]
      exact hopen
    filter_upwards [nhdsWithin_le_nhds hall] with r hr k hk
    have hpos := hr k
    simp [hk, euclNorm] at hpos
  have hcomb := hv_tendsto.mul hprod_tendsto
  have hval : (-7 / 2 : ℝ) * (5 : ℝ)⁻¹ = -7 / 10 := by norm_num
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hwDiv_nz_ev] with r hr hnz
  have hr_pos : 0 < r := hr
  have hu_eq : (fun k => boss2DPhi (boss2PhiInv (r • boss2Q0 k))
        (e_θ (argPt (boss2PhiInv (r • boss2Q0 k))))) =
      (fun k => (euclNorm (wDiv r k))⁻¹ • v r k) := by
    funext k
    have hwk_nz : boss2PhiInv (r • boss2Q0 k) ≠ 0 := by
      rw [hw_eq r k]
      intro h0
      have := smul_eq_zero.1 h0
      rcases this with hr0 | hw0
      · linarith
      · exact hnz k hw0
    rw [e_θ_argPt hwk_nz, hw_eq r k, euclNorm_smul (le_of_lt hr_pos)]
    have hrot : rot90 (r • wDiv r k) = r • rot90 (wDiv r k) := by
      apply Prod.ext <;> simp [rot90]
    have hsc : (r * euclNorm (wDiv r k))⁻¹ * r = (euclNorm (wDiv r k))⁻¹ := by
      field_simp [ne_of_gt hr_pos]
    rw [hrot, smul_smul, hsc, map_smul]
  rw [hu_eq, det_squareMatrix_smul]
  have hinv_prod : (euclNorm (wDiv r 0))⁻¹ * (euclNorm (wDiv r 1))⁻¹ *
      (euclNorm (wDiv r 2))⁻¹ * (euclNorm (wDiv r 3))⁻¹ =
      (euclNorm (wDiv r 0) * euclNorm (wDiv r 1) *
       euclNorm (wDiv r 2) * euclNorm (wDiv r 3))⁻¹ := by
    simp only [mul_inv]
  rw [hinv_prod]
  ring

/-! ## Explicit Logarithmic Spiral `g(θ) = 1 / log(θ + 3)` and Unconditional Corollary 4.2 -/

/-- Logarithmic spiral profile `g(θ) = 1 / ln(θ + 3)`. -/
noncomputable def boss2LogG (θ : ℝ) : ℝ := (Real.log (θ + 3))⁻¹

/-- Derivative `g'(θ) = -1 / ((θ + 3) (ln(θ + 3))²)`. -/
noncomputable def boss2LogGDeriv (θ : ℝ) : ℝ := -((θ + 3) * (Real.log (θ + 3)) ^ 2)⁻¹

lemma log_add_three_gt_one {θ : ℝ} (hθ : 0 ≤ θ) : 1 < Real.log (θ + 3) := by
  have he : Real.exp 1 < θ + 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos 1) he
  simpa [Real.log_exp] using hlog

lemma hasDerivAt_boss2LogG {θ : ℝ} (hθ : 0 ≤ θ) :
    HasDerivAt boss2LogG (boss2LogGDeriv θ) θ := by
  have hpos : 0 < θ + 3 := by linarith
  have hlog_pos : 0 < Real.log (θ + 3) := lt_trans zero_lt_one (log_add_three_gt_one hθ)
  have h1 : HasDerivAt (fun t : ℝ => t + 3) 1 θ := (hasDerivAt_id θ).add_const 3
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t + 3)) ((θ + 3)⁻¹) θ := by
    have h := h1.log (ne_of_gt hpos)
    rw [one_div] at h
    exact h
  have hinv := hlog.inv (ne_of_gt hlog_pos)
  have hdeq : -((θ + 3)⁻¹) / Real.log (θ + 3) ^ 2 = boss2LogGDeriv θ := by
    unfold boss2LogGDeriv
    field_simp [ne_of_gt hpos, ne_of_gt hlog_pos]
  rw [hdeq] at hinv
  exact hinv

lemma boss2LogG_pos {θ : ℝ} (hθ : 0 ≤ θ) : 0 < boss2LogG θ :=
  inv_pos.2 (lt_trans zero_lt_one (log_add_three_gt_one hθ))

lemma boss2LogG_strictAnti : StrictAntiOn boss2LogG (Set.Ici (0 : ℝ)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hlog1 : 0 < Real.log (θ₁ + 3) := lt_trans zero_lt_one (log_add_three_gt_one hθ₁)
  have hlog_lt : Real.log (θ₁ + 3) < Real.log (θ₂ + 3) :=
    Real.log_lt_log (by linarith [Set.mem_Ici.1 hθ₁]) (by linarith)
  exact inv_strictAnti₀ hlog1 hlog_lt

lemma boss2LogG_tendsto : Filter.Tendsto boss2LogG Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun θ : ℝ => θ + 3) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 3 Filter.tendsto_id
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp h1)

lemma boss2LogGDeriv_anti : AntitoneOn (fun θ => |boss2LogGDeriv θ|) (Set.Ici (0 : ℝ)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  have h1 : 0 < θ₁ + 3 := by linarith [Set.mem_Ici.1 hθ₁]
  have h2 : 0 < θ₂ + 3 := by linarith [Set.mem_Ici.1 hθ₂]
  have hlog1 : 0 < Real.log (θ₁ + 3) := lt_trans zero_lt_one (log_add_three_gt_one hθ₁)
  have hlog2 : 0 < Real.log (θ₂ + 3) := lt_trans zero_lt_one (log_add_three_gt_one hθ₂)
  have hlog_le : Real.log (θ₁ + 3) ≤ Real.log (θ₂ + 3) :=
    Real.log_le_log h1 (by linarith)
  have hden1 : 0 < (θ₁ + 3) * (Real.log (θ₁ + 3)) ^ 2 := by positivity
  have hden2 : 0 < (θ₂ + 3) * (Real.log (θ₂ + 3)) ^ 2 := by positivity
  have hden_le : (θ₁ + 3) * (Real.log (θ₁ + 3)) ^ 2 ≤ (θ₂ + 3) * (Real.log (θ₂ + 3)) ^ 2 := by
    have hsq : (Real.log (θ₁ + 3)) ^ 2 ≤ (Real.log (θ₂ + 3)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlog1) hlog_le 2
    exact mul_le_mul (by linarith) hsq (sq_nonneg _) (by linarith)
  simp only [boss2LogGDeriv, abs_neg, abs_of_pos (inv_pos.2 hden1), abs_of_pos (inv_pos.2 hden2)]
  exact inv_anti₀ hden1 hden_le

/-- Elementary exponential growth lower bound `x^4 / 24 ≤ exp x` for `x ≥ 0`. -/
private lemma pow_four_div_24_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  have h0 : 0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by positivity
  linarith

/-- For `g(θ) = 1 / ln(θ + 3)`, the coil gap satisfies `Δ(r) / r³ → 0` as `r → 0⁺`. -/
theorem boss2LogG_gap_o_r3 :
    Filter.Tendsto (fun r : ℝ => coilGap boss2LogG boss2LogGDeriv 0 r / r ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlin : Filter.Tendsto (fun r : ℝ => 96 * Real.pi * r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Filter.Tendsto (fun r : ℝ => 96 * Real.pi * r) (nhds 0) (nhds (96 * Real.pi * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hlin
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg (coilGap_nonneg _ _ _ _) (pow_nonneg (le_of_lt hr) 3)
  · have hmem : Set.Ioo (0 : ℝ) (1 / 4) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with r hr
    have hr_pos : 0 < r := hr.1
    have hr_lt : r < 1 / 4 := hr.2
    set x : ℝ := 1 / r
    have hx_gt : 4 < x := by
      dsimp [x]; rw [lt_div_iff₀ hr_pos]; linarith
    have hx_nonneg : 0 ≤ x := by linarith
    have hexp_ge : x ^ 4 / 24 ≤ Real.exp x := pow_four_div_24_le_exp hx_nonneg
    have hexp_big : 4 * Real.pi ≤ Real.exp x := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hsum := Real.sum_le_exp_of_nonneg hx_nonneg 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      norm_num at hsum
      have hx2 : (16 : ℝ) ≤ x ^ 2 := by nlinarith
      have hx3 : (64 : ℝ) ≤ x ^ 3 := by nlinarith
      have hx4 : (256 : ℝ) ≤ x ^ 4 := by nlinarith
      linarith
    have hgap_le : coilGap boss2LogG boss2LogGDeriv 0 r ≤ 96 * Real.pi * r ^ 4 := by
      refine coilGap_le (by positivity) (fun θ hθ hlo _ => ?_)
      have hθ0 : 0 ≤ θ := by linarith [Real.pi_pos]
      have hθ2 : 0 ≤ θ + 2 * Real.pi := by linarith [Real.pi_pos]
      have hlog_pos2 : 0 < Real.log (θ + 2 * Real.pi + 3) :=
        lt_trans zero_lt_one (log_add_three_gt_one hθ2)
      -- From `(log (θ + 2π + 3))⁻¹ ≤ r`, deduce `exp x ≤ θ + 2π + 3`.
      have hlog_ge : x ≤ Real.log (θ + 2 * Real.pi + 3) := by
        dsimp [x]; rw [div_le_iff₀ hr_pos]
        have h1 : 1 ≤ r * Real.log (θ + 2 * Real.pi + 3) := by
          have := mul_le_mul_of_nonneg_right hlo (le_of_lt hlog_pos2)
          rw [boss2LogG, inv_mul_cancel₀ (ne_of_gt hlog_pos2)] at this
          exact this
        linarith
      have hexp_le : Real.exp x ≤ θ + 2 * Real.pi + 3 := by
        have h1 := Real.exp_le_exp.2 hlog_ge
        rwa [Real.exp_log (by linarith)] at h1
      have hθ3_ge : (1 / 2 : ℝ) * Real.exp x ≤ θ + 3 := by linarith
      have hlog_ge1 : 1 ≤ Real.log (θ + 3) := le_of_lt (log_add_three_gt_one hθ0)
      have hden_ge : (1 / 2 : ℝ) * Real.exp x ≤ (θ + 3) * (Real.log (θ + 3)) ^ 2 := by
        have hsq : 1 ≤ (Real.log (θ + 3)) ^ 2 := by nlinarith
        have hpos3 : 0 ≤ θ + 3 := by linarith
        nlinarith
      have hden_pos : 0 < (θ + 3) * (Real.log (θ + 3)) ^ 2 := by
        have : 0 < (1 / 2 : ℝ) * Real.exp x := by positivity
        linarith
      have habs_g' : |boss2LogGDeriv θ| = ((θ + 3) * (Real.log (θ + 3)) ^ 2)⁻¹ := by
        rw [boss2LogGDeriv, abs_neg, abs_of_pos (inv_pos.2 hden_pos)]
      rw [habs_g']
      have hinv_le : ((θ + 3) * (Real.log (θ + 3)) ^ 2)⁻¹ ≤ ((1 / 2 : ℝ) * Real.exp x)⁻¹ :=
        inv_anti₀ (by positivity) hden_ge
      have hinv_exp : ((1 / 2 : ℝ) * Real.exp x)⁻¹ ≤ 48 * r ^ 4 := by
        have h1 : (1 / 2 : ℝ) * (x ^ 4 / 24) ≤ (1 / 2 : ℝ) * Real.exp x := by linarith
        have h2 : (1 / 2 : ℝ) * (x ^ 4 / 24) = (48 * r ^ 4)⁻¹ := by
          dsimp [x]; field_simp [ne_of_gt hr_pos]; ring
        rw [h2] at h1
        have h3 := inv_anti₀ (by positivity) h1
        simpa using h3
      calc 2 * Real.pi * ((θ + 3) * (Real.log (θ + 3)) ^ 2)⁻¹
          ≤ 2 * Real.pi * (48 * r ^ 4) :=
            mul_le_mul_of_nonneg_left (hinv_le.trans hinv_exp) (by positivity)
        _ = 96 * Real.pi * r ^ 4 := by ring
    calc coilGap boss2LogG boss2LogGDeriv 0 r / r ^ 3
        ≤ (96 * Real.pi * r ^ 4) / r ^ 3 :=
          div_le_div_of_nonneg_right hgap_le (pow_nonneg (le_of_lt hr_pos) 3)
      _ = 96 * Real.pi * r := by field_simp [ne_of_gt hr_pos]

/-- **Corollary 4.2 (Unconditional Boss #2 Theorem)**:
The warped logarithmic spiral arm `θ ↦ boss2Phi ((1 / ln(θ + 3)) • e_r(θ))` (`θ ≥ 0`)
contains infinitely many pairwise distinct non-degenerate inscribed squares. -/
theorem corollary_boss2_log_spiral :
    Set.Infinite
      { Q : Quad | (∀ k, ∃ θ ≥ (0 : ℝ), Q k = boss2Phi (boss2LogG θ • e_r θ)) ∧ IsNondegSquare Q } := by
  -- Extract `r₁ > 0` such that `(7/20) * r ≤ |det L(r)|` on `(0, r₁)` from `boss2_det_asymptotic`.
  have hball := (Metric.tendsto_nhdsWithin_nhds.1 boss2_det_asymptotic) (7 / 20 : ℝ) (by norm_num)
  obtain ⟨r₁, hr₁_pos, hr₁_prop⟩ := hball
  have hdet_lower : ∀ r ∈ Set.Ioo (0 : ℝ) r₁,
      (7 / 20 : ℝ) * r ≤ |(squareMatrix (fun k =>
        boss2DPhi (boss2PhiInv (r • boss2Q0 k))
          (e_θ (argPt (boss2PhiInv (r • boss2Q0 k)))))).det| := by
    intro r hr
    have hdist : dist r 0 < r₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2
    have hlt := hr₁_prop hr.1 hdist
    rw [Real.dist_eq] at hlt
    have h1 : (squareMatrix (fun k =>
        boss2DPhi (boss2PhiInv (r • boss2Q0 k))
          (e_θ (argPt (boss2PhiInv (r • boss2Q0 k)))))).det / r ≤ -7 / 20 := by
      have := (abs_lt.1 hlt).2
      linarith
    have h2 : (7 / 20 : ℝ) ≤ |(squareMatrix (fun k =>
        boss2DPhi (boss2PhiInv (r • boss2Q0 k))
          (e_θ (argPt (boss2PhiInv (r • boss2Q0 k)))))).det / r| := by
      rw [abs_of_neg (by linarith)]
      linarith
    rw [abs_div, abs_of_pos hr.1, le_div_iff₀ hr.1] at h2
    exact h2
  exact theorem_boss2_infinite_squares
    (R_dom := 1) (K₁ := 2) (K₂ := 5) zero_lt_one (by norm_num) (by norm_num)
    (fun p _ => boss2Phi_rightInv p) boss2PhiInv_zero hasFDerivAt_boss2PhiInv_zero
    hasFDerivAt_boss2Phi boss2DPhi_bounds_on_disk1.1 boss2DPhi_bounds_on_disk1.2
    (fun θ hθ => hasDerivAt_boss2LogG hθ) (fun θ hθ => boss2LogG_pos hθ)
    boss2LogG_strictAnti boss2LogG_tendsto boss2LogGDeriv_anti boss2LogG_gap_o_r3
    boss2Q0 boss2Q0_isNondegSquare.1 boss2Q0_isNondegSquare.2 boss2Q0_ne_zero
    (by norm_num : (0 : ℝ) < 7 / 20) hr₁_pos hdet_lower

end ToeplitzPicket
