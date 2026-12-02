import ToeplitzPicket.Basic
import Mathlib.Topology.MetricSpace.Contracting

namespace ToeplitzPicket

/-- Helper: `‖s‖ ≤ r` on `Vec4` iff `∀ k, |s k| ≤ r`. -/
lemma norm_vec4_le_iff {s : Vec4} {r : ℝ} (hr : 0 ≤ r) :
    ‖s‖ ≤ r ↔ ∀ k : Fin 4, |s k| ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  simp [Real.norm_eq_abs]

/-- **Lemma 2.1 (Transverse four-arc contraction)**:
Let `Q` be a square (`F Q = 0`) and `u` be four tangent directions such that `L(u)` is
invertible via `L_equiv` with `‖L_equiv⁻¹‖_op ≤ C_L`. Suppose four curves `C_k : ℝ → ℝ²`
have remainders `E_k(s) = C_k(s) - Q_k - s • u_k` satisfying `‖E_k(0)‖ ≤ η` and
`‖E_k(s) - E_k(t)‖ ≤ λ |s - t|` on `[-h, h]`. If `4 C_L λ ≤ 1/2` and `ρ := 8 C_L η ≤ h`,
then there exists a unique `s* ∈ [-ρ, ρ]⁴` such that `F (fun k => C k (s* k)) = 0`. -/
theorem lemma_transverse_contraction
    (Q u : Quad) (hQ : F Q = 0)
    (L_equiv : Vec4 ≃L[ℝ] Vec4) (hL : (L_equiv : Vec4 →L[ℝ] Vec4) = L_op u)
    {C_L h η lam : ℝ} (hCL_nonneg : 0 ≤ C_L)
    (hCL : ‖(L_equiv.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C_L)
    (hη : 0 ≤ η) (hlam : 0 ≤ lam)
    (C : Fin 4 → ℝ → Pt)
    (hE0 : ∀ k, ‖C k 0 - Q k‖ ≤ η)
    (hELip : ∀ k, ∀ s ∈ Set.Icc (-h) h, ∀ t ∈ Set.Icc (-h) h,
      ‖(C k s - Q k - s • u k) - (C k t - Q k - t • u k)‖ ≤ lam * |s - t|)
    (h_contr : 4 * C_L * lam ≤ 1 / 2)
    (h_rad : 8 * C_L * η ≤ h) :
    ∃ s : Vec4, ‖s‖ ≤ 8 * C_L * η ∧ F (fun k => C k (s k)) = 0 ∧
      (∀ t : Vec4, ‖t‖ ≤ 8 * C_L * η → F (fun k => C k (t k)) = 0 → t = s) := by
  set ρ : ℝ := 8 * C_L * η
  have hρ_nonneg : 0 ≤ ρ := by positivity
  set E : Fin 4 → ℝ → Pt := fun k s => C k s - Q k - s • u k
  set G : Vec4 → Vec4 := fun s => -(L_equiv.symm (F (fun k => E k (s k))))
  -- Equivalence between `G s = s` and `F (fun k => C k (s k)) = 0`.
  have hfix_iff : ∀ s : Vec4, G s = s ↔ F (fun k => C k (s k)) = 0 := by
    intro s
    have hdecomp : F (fun k => C k (s k)) = L_op u s + F (fun k => E k (s k)) := by
      have hpt : (fun k => C k (s k)) = Q + (fun k => s k • u k) + (fun k => E k (s k)) := by
        ext k <;> simp [E]
      rw [hpt, map_add, map_add, hQ, zero_add, L_op_apply]
    constructor
    · intro hG
      have h1 : L_equiv s = -(F (fun k => E k (s k))) := by
        have := congrArg L_equiv hG
        simpa [G, map_neg] using this.symm
      have h2 : L_op u s = -(F (fun k => E k (s k))) := by
        simpa [← hL] using h1
      rw [hdecomp, h2, neg_add_cancel]
    · intro hF
      rw [hdecomp] at hF
      have h1 : F (fun k => E k (s k)) = -(L_equiv s) := by
        have : L_equiv s = L_op u s := by rw [← hL]; rfl
        rw [this]
        exact eq_neg_of_add_eq_zero_right hF
      simp [G, h1, map_neg]
  -- Contraction estimate on `Metric.closedBall (0 : Vec4) ρ`.
  have hG_lip : ∀ s t : Vec4, ‖s‖ ≤ ρ → ‖t‖ ≤ ρ →
      ‖G s - G t‖ ≤ (1 / 2 : ℝ) * ‖s - t‖ := by
    intro s t hs ht
    have hsub : G s - G t = -(L_equiv.symm (F (fun k => E k (s k) - E k (t k)))) := by
      simp only [G]
      have h1 : -(L_equiv.symm (F (fun k => E k (s k)))) - -(L_equiv.symm (F (fun k => E k (t k)))) =
          -(L_equiv.symm (F (fun k => E k (s k)) - F (fun k => E k (t k)))) := by
        rw [map_sub]; abel
      rw [h1, ← map_sub]
      rfl
    rw [hsub, norm_neg]
    have hcoord : ∀ k, ‖E k (s k) - E k (t k)‖ ≤ lam * ‖s - t‖ := by
      intro k
      have hsk : s k ∈ Set.Icc (-h) h := by
        have habs : |s k| ≤ ρ := (norm_vec4_le_iff hρ_nonneg).1 hs k
        exact abs_le.1 (habs.trans h_rad)
      have htk : t k ∈ Set.Icc (-h) h := by
        have habs : |t k| ≤ ρ := (norm_vec4_le_iff hρ_nonneg).1 ht k
        exact abs_le.1 (habs.trans h_rad)
      have hst : |s k - t k| ≤ ‖s - t‖ := by
        simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (s - t) k
      calc ‖E k (s k) - E k (t k)‖ ≤ lam * |s k - t k| := hELip k (s k) hsk (t k) htk
        _ ≤ lam * ‖s - t‖ := mul_le_mul_of_nonneg_left hst hlam
    have hFbound : ‖F (fun k => E k (s k) - E k (t k))‖ ≤ 4 * (lam * ‖s - t‖) :=
      norm_F_le_of_coord _ (by positivity) hcoord
    calc ‖L_equiv.symm (F (fun k => E k (s k) - E k (t k)))‖
        ≤ ‖(L_equiv.symm : Vec4 →L[ℝ] Vec4)‖ * ‖F (fun k => E k (s k) - E k (t k))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C_L * (4 * (lam * ‖s - t‖)) :=
          mul_le_mul hCL hFbound (norm_nonneg _) hCL_nonneg
      _ = (4 * C_L * lam) * ‖s - t‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖s - t‖ := mul_le_mul_of_nonneg_right h_contr (norm_nonneg _)
  -- Estimate at `0`: `‖G 0‖ ≤ ρ / 2`.
  have hG0 : ‖G 0‖ ≤ ρ / 2 := by
    simp only [G, norm_neg]
    have hcoord : ∀ k, ‖E k 0‖ ≤ η := by
      intro k
      simpa [E] using hE0 k
    have hF0 : ‖F (fun k => E k 0)‖ ≤ 4 * η := norm_F_le_of_coord _ hη hcoord
    calc ‖L_equiv.symm (F (fun k => E k 0))‖
        ≤ ‖(L_equiv.symm : Vec4 →L[ℝ] Vec4)‖ * ‖F (fun k => E k 0)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C_L * (4 * η) := mul_le_mul hCL hF0 (norm_nonneg _) hCL_nonneg
      _ = ρ / 2 := by ring
  -- Self-map on `B := Metric.closedBall (0 : Vec4) ρ`.
  have hG_mem : ∀ s : Vec4, ‖s‖ ≤ ρ → ‖G s‖ ≤ ρ := by
    intro s hs
    have h0 : ‖(0 : Vec4)‖ ≤ ρ := by simpa using hρ_nonneg
    have hdiff := hG_lip s 0 hs h0
    simp only [sub_zero] at hdiff
    calc ‖G s‖ = ‖(G s - G 0) + G 0‖ := by abel_nf
      _ ≤ ‖G s - G 0‖ + ‖G 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖s‖ + ρ / 2 := add_le_add hdiff hG0
      _ ≤ (1 / 2 : ℝ) * ρ + ρ / 2 := by linarith
      _ = ρ := by ring
  -- Define the restricted map on the complete subtype `B = Metric.closedBall 0 ρ`.
  let B := Metric.closedBall (0 : Vec4) ρ
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have hB_mem : ∀ x : B, ‖x.1‖ ≤ ρ := fun x => by
    have hx : x.1 ∈ Metric.closedBall (0 : Vec4) ρ := x.2
    rwa [Metric.mem_closedBall, dist_zero_right] at hx
  let GB : B → B := fun x =>
    ⟨G x.1, by
      change G x.1 ∈ Metric.closedBall (0 : Vec4) ρ
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hG_mem x.1 (hB_mem x)⟩
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hK_lt : K < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  have hGB_contr : ContractingWith K GB := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    change dist (G x.1) (G y.1) ≤ (1 / 2 : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hG_lip x.1 y.1 (hB_mem x) (hB_mem y)
  let x0 : B := ⟨0, by change (0 : Vec4) ∈ Metric.closedBall (0 : Vec4) ρ; simp [Metric.mem_closedBall, hρ_nonneg]⟩
  have : Nonempty B := ⟨x0⟩
  obtain ⟨x_star, hx_fix, _, _⟩ := hGB_contr.exists_fixedPoint x0 (edist_ne_top _ _)
  refine ⟨x_star.1, hB_mem x_star, ?_, ?_⟩
  · rw [← hfix_iff]
    exact congrArg Subtype.val hx_fix
  · intro t ht hFt
    let xt : B := ⟨t, by
      change t ∈ Metric.closedBall (0 : Vec4) ρ
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ht⟩
    have hxt_fix : Function.IsFixedPt GB xt := by
      apply Subtype.ext
      exact (hfix_iff t).2 hFt
    have heq : xt = x_star :=
      (hGB_contr.fixedPoint_unique hxt_fix).trans (hGB_contr.fixedPoint_unique hx_fix).symm
    exact congrArg Subtype.val heq

/-- **Neumann series stability lemma** for operators on `Vec4`:
If `L₀ : Vec4 ≃L[ℝ] Vec4` satisfies `‖L₀⁻¹‖_op ≤ C₀` and `‖L - L₀‖_op * C₀ ≤ 1/2`,
then `L` is invertible as a `ContinuousLinearEquiv` with `‖L⁻¹‖_op ≤ 2 * C₀`. -/
theorem neumann_inv_bound
    (L₀ : Vec4 ≃L[ℝ] Vec4) (L : Vec4 →L[ℝ] Vec4)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hL₀ : ‖(L₀.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C₀)
    (hdiff : ‖L - (L₀ : Vec4 →L[ℝ] Vec4)‖ * C₀ ≤ 1 / 2) :
    ∃ L_equiv : Vec4 ≃L[ℝ] Vec4,
      (L_equiv : Vec4 →L[ℝ] Vec4) = L ∧
      ‖(L_equiv.symm : Vec4 →L[ℝ] Vec4)‖ ≤ 2 * C₀ := by
  set A : Vec4 →L[ℝ] Vec4 := (L₀.symm : Vec4 →L[ℝ] Vec4).comp ((L₀ : Vec4 →L[ℝ] Vec4) - L)
  have hA_norm : ‖A‖ ≤ 1 / 2 := by
    have hnorm_sub : ‖(L₀ : Vec4 →L[ℝ] Vec4) - L‖ = ‖L - (L₀ : Vec4 →L[ℝ] Vec4)‖ :=
      norm_sub_rev _ _
    calc ‖A‖ ≤ ‖(L₀.symm : Vec4 →L[ℝ] Vec4)‖ * ‖(L₀ : Vec4 →L[ℝ] Vec4) - L‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C₀ * ‖L - (L₀ : Vec4 →L[ℝ] Vec4)‖ := by
          rw [hnorm_sub]
          exact mul_le_mul_of_nonneg_right hL₀ (norm_nonneg _)
      _ = ‖L - (L₀ : Vec4 →L[ℝ] Vec4)‖ * C₀ := mul_comm _ _
      _ ≤ 1 / 2 := hdiff
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hK_lt : K < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  have hT_contr : ∀ y : Vec4, ContractingWith K (fun x : Vec4 => L₀.symm y + A x) := by
    intro y
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul (fun x₁ x₂ => ?_)⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : (L₀.symm y + A x₁) - (L₀.symm y + A x₂) = A (x₁ - x₂) := by
      rw [map_sub]; abel
    rw [hsub]
    calc ‖A (x₁ - x₂)‖ ≤ ‖A‖ * ‖x₁ - x₂‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right hA_norm (norm_nonneg _)
  have hsol_iff : ∀ y x : Vec4, L₀.symm y + A x = x ↔ L x = y := by
    intro y x
    have hAx : A x = x - L₀.symm (L x) := by
      simp [A]
    constructor
    · intro h
      rw [hAx] at h
      have h1 : L₀.symm y = L₀.symm (L x) := by
        have hsub : L₀.symm y - L₀.symm (L x) = 0 := by
          calc L₀.symm y - L₀.symm (L x)
              = (L₀.symm y + (x - L₀.symm (L x))) - x := by abel
            _ = x - x := by rw [h]
            _ = 0 := sub_self x
        exact sub_eq_zero.1 hsub
      exact (L₀.symm.injective h1).symm
    · intro h
      rw [hAx, h]
      abel
  -- For every `y`, pick the unique solution `invFun y` of `L x = y`.
  have hex : ∀ y : Vec4, ∃ x : Vec4, L x = y := by
    intro y
    obtain ⟨x, hx, _, _⟩ := (hT_contr y).exists_fixedPoint 0 (edist_ne_top _ _)
    exact ⟨x, (hsol_iff y x).1 hx⟩
  have hunique : ∀ y x₁ x₂ : Vec4, L x₁ = y → L x₂ = y → x₁ = x₂ := by
    intro y x₁ x₂ h1 h2
    exact ((hT_contr y).fixedPoint_unique ((hsol_iff y x₁).2 h1)).trans
      ((hT_contr y).fixedPoint_unique ((hsol_iff y x₂).2 h2)).symm
  choose invFun hinv_right using hex
  have hinv_left : ∀ x : Vec4, invFun (L x) = x := fun x =>
    hunique (L x) (invFun (L x)) x (hinv_right (L x)) rfl
  have hinv_norm : ∀ y : Vec4, ‖invFun y‖ ≤ (2 * C₀) * ‖y‖ := by
    intro y
    have hfix : invFun y = L₀.symm y + A (invFun y) := ((hsol_iff y (invFun y)).2 (hinv_right y)).symm
    have h1 : ‖invFun y‖ ≤ ‖L₀.symm y‖ + ‖A (invFun y)‖ := by
      calc ‖invFun y‖ = ‖L₀.symm y + A (invFun y)‖ := by rw [← hfix]
        _ ≤ ‖L₀.symm y‖ + ‖A (invFun y)‖ := norm_add_le _ _
    have h2 : ‖L₀.symm y‖ ≤ C₀ * ‖y‖ := by
      calc ‖L₀.symm y‖ ≤ ‖(L₀.symm : Vec4 →L[ℝ] Vec4)‖ * ‖y‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₀ * ‖y‖ := mul_le_mul_of_nonneg_right hL₀ (norm_nonneg _)
    have h3 : ‖A (invFun y)‖ ≤ (1 / 2 : ℝ) * ‖invFun y‖ := by
      calc ‖A (invFun y)‖ ≤ ‖A‖ * ‖invFun y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 / 2 : ℝ) * ‖invFun y‖ := mul_le_mul_of_nonneg_right hA_norm (norm_nonneg _)
    linarith
  let invLin : Vec4 →ₗ[ℝ] Vec4 :=
    { toFun := invFun
      map_add' := fun y₁ y₂ => hunique (y₁ + y₂) (invFun (y₁ + y₂)) (invFun y₁ + invFun y₂)
        (hinv_right (y₁ + y₂)) (by rw [map_add, hinv_right, hinv_right])
      map_smul' := fun c y => hunique (c • y) (invFun (c • y)) (c • invFun y)
        (hinv_right (c • y)) (by rw [map_smul, hinv_right]) }
  let invCLM : Vec4 →L[ℝ] Vec4 := invLin.mkContinuous (2 * C₀) hinv_norm
  let L_equiv : Vec4 ≃L[ℝ] Vec4 :=
    { toLinearEquiv :=
        { toFun := L
          invFun := invCLM
          map_add' := map_add L
          map_smul' := map_smul L
          left_inv := hinv_left
          right_inv := hinv_right }
      continuous_toFun := L.continuous
      continuous_invFun := invCLM.continuous }
  refine ⟨L_equiv, by ext s i; rfl, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => hinv_norm y)

end ToeplitzPicket
