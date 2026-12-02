import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Basic

namespace ToeplitzPicket

/-- A point in `ℝ²`, equipped with Mathlib's product `ℓ^∞` norm `‖(x, y)‖ = max |x| |y|`. -/
abbrev Pt := ℝ × ℝ

/-- A vector in `ℝ⁴`, equipped with Mathlib's pi `ℓ^∞` norm `‖v‖ = max_i |v i|`. -/
abbrev Vec4 := Fin 4 → ℝ

/-- A quadruple of points in `ℝ²`, equipped with the `ℓ^∞` norm `‖P‖ = max_k ‖P k‖`. -/
abbrev Quad := Fin 4 → Pt

/-- Radial unit vector `e_r(θ) = (cos θ, sin θ)`. -/
noncomputable def e_r (θ : ℝ) : Pt := (Real.cos θ, Real.sin θ)

/-- Tangential unit vector `e_θ(θ) = (-sin θ, cos θ)`. -/
noncomputable def e_θ (θ : ℝ) : Pt := (-Real.sin θ, Real.cos θ)

/-- Counterclockwise 90° rotation `(x, y) ↦ (-y, x)`. -/
def rot90 (p : Pt) : Pt := (-p.2, p.1)

lemma norm_pt_eq (p : Pt) : ‖p‖ = max |p.1| |p.2| := by
  simp [Prod.norm_def, Real.norm_eq_abs]

lemma abs_fst_le_norm (p : Pt) : |p.1| ≤ ‖p‖ := by
  rw [norm_pt_eq]
  exact le_max_left _ _

lemma abs_snd_le_norm (p : Pt) : |p.2| ≤ ‖p‖ := by
  rw [norm_pt_eq]
  exact le_max_right _ _

lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have h1 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.cos ((x + y) / 2)| ≤ 1 := Real.abs_cos_le_one _
  calc 2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)|
      ≤ 2 * |(x - y) / 2| * 1 := by
        gcongr
    _ = |x - y| := by
        rw [mul_one, abs_div, abs_two]
        ring

lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
  have h1 : |Real.sin ((x + y) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  calc 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)|
      ≤ 2 * 1 * |(x - y) / 2| := by
        gcongr
    _ = |x - y| := by
        rw [mul_one, abs_div, abs_two]
        ring

lemma norm_e_r_le (θ : ℝ) : ‖e_r θ‖ ≤ 1 := by
  rw [norm_pt_eq]
  exact max_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)

lemma norm_e_θ_le (θ : ℝ) : ‖e_θ θ‖ ≤ 1 := by
  rw [norm_pt_eq]
  simp only [e_θ, abs_neg]
  exact max_le (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ)

lemma norm_e_r_sub_le (θ₁ θ₂ : ℝ) : ‖e_r θ₁ - e_r θ₂‖ ≤ |θ₁ - θ₂| := by
  rw [norm_pt_eq]
  simp only [Prod.fst_sub, Prod.snd_sub, e_r]
  exact max_le (abs_cos_sub_cos_le θ₁ θ₂) (abs_sin_sub_sin_le θ₁ θ₂)

lemma norm_e_θ_sub_le (θ₁ θ₂ : ℝ) : ‖e_θ θ₁ - e_θ θ₂‖ ≤ |θ₁ - θ₂| := by
  rw [norm_pt_eq]
  simp only [Prod.fst_sub, Prod.snd_sub, e_θ]
  refine max_le ?_ (abs_cos_sub_cos_le θ₁ θ₂)
  have h : -Real.sin θ₁ - -Real.sin θ₂ = -(Real.sin θ₁ - Real.sin θ₂) := by ring
  rw [h, abs_neg]
  exact abs_sin_sub_sin_le θ₁ θ₂

lemma norm_rot90 (p : Pt) : ‖rot90 p‖ = ‖p‖ := by
  simp [norm_pt_eq, rot90, max_comm]

/-- Raw definition of the linear square operator `F : (ℝ²)⁴ → ℝ⁴`. -/
def F_fun (P : Quad) : Vec4 :=
  ![ (P 0).1 - (P 1).1 + (P 2).1 - (P 3).1,
     (P 0).2 - (P 1).2 + (P 2).2 - (P 3).2,
     ((P 3).1 - (P 0).1) + ((P 1).2 - (P 0).2),
     ((P 3).2 - (P 0).2) - ((P 1).1 - (P 0).1) ]

/-- `F` as an `ℝ`-linear map. -/
def F_lin : Quad →ₗ[ℝ] Vec4 where
  toFun := F_fun
  map_add' P Q := by
    ext i
    fin_cases i <;> simp [F_fun] <;> ring
  map_smul' c P := by
    ext i
    fin_cases i <;> simp [F_fun] <;> ring

lemma norm_F_lin_le (E : Quad) : ‖F_lin E‖ ≤ 4 * ‖E‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h01 : |(E 0).1| ≤ ‖E‖ := (abs_fst_le_norm (E 0)).trans (norm_le_pi_norm E 0)
  have h02 : |(E 0).2| ≤ ‖E‖ := (abs_snd_le_norm (E 0)).trans (norm_le_pi_norm E 0)
  have h11 : |(E 1).1| ≤ ‖E‖ := (abs_fst_le_norm (E 1)).trans (norm_le_pi_norm E 1)
  have h12 : |(E 1).2| ≤ ‖E‖ := (abs_snd_le_norm (E 1)).trans (norm_le_pi_norm E 1)
  have h21 : |(E 2).1| ≤ ‖E‖ := (abs_fst_le_norm (E 2)).trans (norm_le_pi_norm E 2)
  have h22 : |(E 2).2| ≤ ‖E‖ := (abs_snd_le_norm (E 2)).trans (norm_le_pi_norm E 2)
  have h31 : |(E 3).1| ≤ ‖E‖ := (abs_fst_le_norm (E 3)).trans (norm_le_pi_norm E 3)
  have h32 : |(E 3).2| ≤ ‖E‖ := (abs_snd_le_norm (E 3)).trans (norm_le_pi_norm E 3)
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |(E 0).1 - (E 1).1 + (E 2).1 - (E 3).1| ≤ 4 * ‖E‖
    have h1 := abs_sub ((E 0).1 - (E 1).1 + (E 2).1) (E 3).1
    have h2 := abs_add_le ((E 0).1 - (E 1).1) (E 2).1
    have h3 := abs_sub (E 0).1 (E 1).1
    linarith
  · change |(E 0).2 - (E 1).2 + (E 2).2 - (E 3).2| ≤ 4 * ‖E‖
    have h1 := abs_sub ((E 0).2 - (E 1).2 + (E 2).2) (E 3).2
    have h2 := abs_add_le ((E 0).2 - (E 1).2) (E 2).2
    have h3 := abs_sub (E 0).2 (E 1).2
    linarith
  · change |((E 3).1 - (E 0).1) + ((E 1).2 - (E 0).2)| ≤ 4 * ‖E‖
    have h1 := abs_add_le ((E 3).1 - (E 0).1) ((E 1).2 - (E 0).2)
    have h2 := abs_sub (E 3).1 (E 0).1
    have h3 := abs_sub (E 1).2 (E 0).2
    linarith
  · change |((E 3).2 - (E 0).2) - ((E 1).1 - (E 0).1)| ≤ 4 * ‖E‖
    have h1 := abs_sub ((E 3).2 - (E 0).2) ((E 1).1 - (E 0).1)
    have h2 := abs_sub (E 3).2 (E 0).2
    have h3 := abs_sub (E 1).1 (E 0).1
    linarith

/-- The linear square operator `F : (ℝ²)⁴ →L[ℝ] ℝ⁴`. -/
def F : Quad →L[ℝ] Vec4 :=
  F_lin.mkContinuous 4 norm_F_lin_le

lemma F_apply (P : Quad) : F P = F_fun P := rfl

lemma F_apply_0 (P : Quad) : F P 0 = (P 0).1 - (P 1).1 + (P 2).1 - (P 3).1 := rfl
lemma F_apply_1 (P : Quad) : F P 1 = (P 0).2 - (P 1).2 + (P 2).2 - (P 3).2 := rfl
lemma F_apply_2 (P : Quad) : F P 2 = ((P 3).1 - (P 0).1) + ((P 1).2 - (P 0).2) := rfl
lemma F_apply_3 (P : Quad) : F P 3 = ((P 3).2 - (P 0).2) - ((P 1).1 - (P 0).1) := rfl

/-- Sharp `ℓ^∞` bound: `‖F E‖ ≤ 4 ‖E‖`. -/
theorem norm_F_le (E : Quad) : ‖F E‖ ≤ 4 * ‖E‖ :=
  norm_F_lin_le E

theorem norm_F_le_of_coord (E : Quad) {δ : ℝ} (hδ : 0 ≤ δ) (hE : ∀ k, ‖E k‖ ≤ δ) :
    ‖F E‖ ≤ 4 * δ := by
  have hnorm : ‖E‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).2 hE
  calc ‖F E‖ ≤ 4 * ‖E‖ := norm_F_le E
    _ ≤ 4 * δ := by linarith

/-- A quadruple of points is a (possibly degenerate) positively oriented square iff `F P = 0`. -/
def IsSquare (P : Quad) : Prop := F P = 0

/-- A quadruple of points is a non-degenerate positively oriented square iff `F P = 0` and `P 0 ≠ P 1`. -/
def IsNondegSquare (P : Quad) : Prop := F P = 0 ∧ P 0 ≠ P 1

/-- Geometric characterization: `F P = 0` iff `P` is a parallelogram whose adjacent edge
`P 3 - P 0` is `P 1 - P 0` rotated counterclockwise by `90°`. -/
theorem isSquare_iff_geometry (P : Quad) :
    IsSquare P ↔ (P 2 - P 1 = P 3 - P 0 ∧ P 3 - P 0 = rot90 (P 1 - P 0)) := by
  constructor
  · intro h
    have h0 : (P 0).1 - (P 1).1 + (P 2).1 - (P 3).1 = 0 := by simpa [F_apply_0] using congrFun h 0
    have h1 : (P 0).2 - (P 1).2 + (P 2).2 - (P 3).2 = 0 := by simpa [F_apply_1] using congrFun h 1
    have h2 : ((P 3).1 - (P 0).1) + ((P 1).2 - (P 0).2) = 0 := by simpa [F_apply_2] using congrFun h 2
    have h3 : ((P 3).2 - (P 0).2) - ((P 1).1 - (P 0).1) = 0 := by simpa [F_apply_3] using congrFun h 3
    constructor <;> apply Prod.ext <;> simp [rot90] <;> linarith
  · rintro ⟨hpar, hrot⟩
    have hpar1 := congrArg Prod.fst hpar
    have hpar2 := congrArg Prod.snd hpar
    have hrot1 := congrArg Prod.fst hrot
    have hrot2 := congrArg Prod.snd hrot
    simp only [Prod.fst_sub, Prod.snd_sub, rot90] at hpar1 hpar2 hrot1 hrot2
    ext i
    fin_cases i
    · change (P 0).1 - (P 1).1 + (P 2).1 - (P 3).1 = 0; linarith
    · change (P 0).2 - (P 1).2 + (P 2).2 - (P 3).2 = 0; linarith
    · change ((P 3).1 - (P 0).1) + ((P 1).2 - (P 0).2) = 0; linarith
    · change ((P 3).2 - (P 0).2) - ((P 1).1 - (P 0).1) = 0; linarith

/-- The `4 × 4` matrix representing `L(u₁, u₂, u₃, u₄)(s) = F(s₁ u₁, s₂ u₂, s₃ u₃, s₄ u₄)`. -/
def squareMatrix (u : Quad) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![  (u 0).1,               -(u 1).1,  (u 2).1,  -(u 3).1;
       (u 0).2,               -(u 1).2,  (u 2).2,  -(u 3).2;
      -(u 0).1 - (u 0).2,      (u 1).2,  0,         (u 3).1;
       (u 0).1 - (u 0).2,     -(u 1).1,  0,         (u 3).2 ]

/-- The continuous linear operator `L(u₁, u₂, u₃, u₄) : ℝ⁴ →L[ℝ] ℝ⁴`. -/
def L_lin (u : Quad) : Vec4 →ₗ[ℝ] Vec4 where
  toFun s := F (fun k => s k • u k)
  map_add' s t := by
    have h : (fun k => (s + t) k • u k) = (fun k => s k • u k) + (fun k => t k • u k) := by
      ext k <;> simp [add_smul]
    rw [h, map_add]
  map_smul' c s := by
    have h : (fun k => (c • s) k • u k) = c • (fun k => s k • u k) := by
      ext k <;> simp [mul_smul]
    rw [h, map_smul, RingHom.id_apply]

lemma norm_L_lin_le (u : Quad) (s : Vec4) : ‖L_lin u s‖ ≤ (4 * ‖u‖) * ‖s‖ := by
  have hcoord : ∀ k, ‖s k • u k‖ ≤ ‖u‖ * ‖s‖ := by
    intro k
    rw [norm_smul]
    calc ‖s k‖ * ‖u k‖ ≤ ‖s‖ * ‖u‖ :=
          mul_le_mul (norm_le_pi_norm s k) (norm_le_pi_norm u k) (norm_nonneg _) (norm_nonneg _)
      _ = ‖u‖ * ‖s‖ := mul_comm _ _
  have := norm_F_le_of_coord (fun k => s k • u k) (by positivity) hcoord
  simpa [L_lin, mul_assoc] using this

def L_op (u : Quad) : Vec4 →L[ℝ] Vec4 :=
  (L_lin u).mkContinuous (4 * ‖u‖) (norm_L_lin_le u)

lemma L_op_apply (u : Quad) (s : Vec4) : L_op u s = F (fun k => s k • u k) := rfl

/-- `L_op u` agrees with left multiplication by `squareMatrix u`. -/
theorem L_op_eq_mulVec (u : Quad) (s : Vec4) : L_op u s = (squareMatrix u).mulVec s := by
  ext i
  fin_cases i <;>
    simp [L_op_apply, F_apply, F_fun, squareMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] <;> ring

/-- Lipschitz bound on `u ↦ L_op u` in operator norm: `‖L(u) - L(v)‖_op ≤ 4 ‖u - v‖_∞`. -/
theorem norm_L_op_sub_le (u v : Quad) : ‖L_op u - L_op v‖ ≤ 4 * ‖u - v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro s
  have hsub : (L_op u - L_op v) s = F (fun k => s k • (u k - v k)) := by
    change F (fun k => s k • u k) - F (fun k => s k • v k) = F (fun k => s k • (u k - v k))
    rw [← map_sub]
    congr 1
    ext k <;> simp [smul_sub]
  rw [hsub]
  have hcoord : ∀ k, ‖s k • (u k - v k)‖ ≤ ‖u - v‖ * ‖s‖ := by
    intro k
    rw [norm_smul]
    have hk : ‖u k - v k‖ ≤ ‖u - v‖ := by
      simpa [Pi.sub_apply] using norm_le_pi_norm (u - v) k
    calc ‖s k‖ * ‖u k - v k‖ ≤ ‖s‖ * ‖u - v‖ :=
          mul_le_mul (norm_le_pi_norm s k) hk (norm_nonneg _) (norm_nonneg _)
      _ = ‖u - v‖ * ‖s‖ := mul_comm _ _
  have := norm_F_le_of_coord (fun k => s k • (u k - v k)) (by positivity) hcoord
  linarith

/-- Explicit algebraic expansion of `det (squareMatrix u)`. -/
theorem det_squareMatrix_formula (u : Quad) :
    (squareMatrix u).det =
      ((u 0).1 * (u 2).2 - (u 0).2 * (u 2).1) * ((u 1).1 * (u 3).2 - (u 1).2 * (u 3).1) +
      ((u 0).1 * (u 2).1 - (u 0).2 * (u 2).2) * (-(u 1).1 * (u 3).2 - (u 1).2 * (u 3).1) +
      ((u 0).1 * (u 2).2 + (u 0).2 * (u 2).1) * ((u 1).1 * (u 3).1 - (u 1).2 * (u 3).2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, squareMatrix, Fin.succAbove]
  ring

/-- **Proposition 1.2 (1)**: Exact trigonometric formula for the `4 × 4` square Jacobian
determinant. -/
theorem det_squareMatrix_trig (r α : Fin 4 → ℝ) :
    (squareMatrix (fun k => r k • e_r (α k))).det =
      (r 0 * r 1 * r 2 * r 3) *
        (Real.sin (α 0 - α 2) * Real.sin (α 1 - α 3) +
         Real.sin (α 0 + α 2 - α 1 - α 3)) := by
  rw [det_squareMatrix_formula]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e_r]
  have hsin02 : Real.sin (α 0 - α 2) =
      Real.sin (α 0) * Real.cos (α 2) - Real.cos (α 0) * Real.sin (α 2) :=
    Real.sin_sub (α 0) (α 2)
  have hsin13 : Real.sin (α 1 - α 3) =
      Real.sin (α 1) * Real.cos (α 3) - Real.cos (α 1) * Real.sin (α 3) :=
    Real.sin_sub (α 1) (α 3)
  have hcomb : α 0 + α 2 - α 1 - α 3 = (α 0 + α 2) - (α 1 + α 3) := by ring
  rw [hcomb, hsin02, hsin13, Real.sin_sub, Real.sin_add, Real.cos_add, Real.sin_add, Real.cos_add]
  ring

/-- Scaling column `k` of `squareMatrix u` by `c k` multiplies the determinant by `∏ k, c k`. -/
theorem det_squareMatrix_smul (c : Fin 4 → ℝ) (u : Quad) :
    (squareMatrix (fun k => c k • u k)).det =
      (c 0 * c 1 * c 2 * c 3) * (squareMatrix u).det := by
  have hmat : squareMatrix (fun k => c k • u k) = squareMatrix u * Matrix.diagonal c := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [squareMatrix, Matrix.mul_diagonal] <;> ring
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
  ring

/-- Elementary lemma: if a real `4 × 4` matrix kills a nonzero vector, its determinant is `0`. -/
lemma det_eq_zero_of_mulVec_eq_zero {M : Matrix (Fin 4) (Fin 4) ℝ} {v : Vec4}
    (hv : v ≠ 0) (hMv : M.mulVec v = 0) : M.det = 0 := by
  by_contra hdet
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (M⁻¹ * M).mulVec v := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]
      _ = M⁻¹.mulVec (M.mulVec v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
      _ = M⁻¹.mulVec 0 := by rw [hMv]
      _ = 0 := Matrix.mulVec_zero _
  exact hv hv0

/-- **Proposition 1.2 (2a) (Homothety Obstruction / Trap B)**:
On any square `P` (`F P = 0`), the purely radial Jacobian matrix `squareMatrix P` is singular,
because `(1, 1, 1, 1)` lies in its kernel. -/
theorem det_radial_eq_zero_of_isSquare (P : Quad) (hP : IsSquare P) :
    (squareMatrix P).det = 0 := by
  have hker : (squareMatrix P).mulVec (fun _ => (1 : ℝ)) = 0 := by
    rw [← L_op_eq_mulVec, L_op_apply]
    simpa [IsSquare] using hP
  exact det_eq_zero_of_mulVec_eq_zero (fun h => one_ne_zero (congrFun h 0)) hker

/-- Rotating every vertex of a square by `90°` yields a square. -/
lemma isSquare_rot90 (P : Quad) (hP : IsSquare P) : IsSquare (fun k => rot90 (P k)) := by
  have h0 : (P 0).1 - (P 1).1 + (P 2).1 - (P 3).1 = 0 := by simpa [F_apply_0] using congrFun hP 0
  have h1 : (P 0).2 - (P 1).2 + (P 2).2 - (P 3).2 = 0 := by simpa [F_apply_1] using congrFun hP 1
  have h2 : ((P 3).1 - (P 0).1) + ((P 1).2 - (P 0).2) = 0 := by simpa [F_apply_2] using congrFun hP 2
  have h3 : ((P 3).2 - (P 0).2) - ((P 1).1 - (P 0).1) = 0 := by simpa [F_apply_3] using congrFun hP 3
  ext i
  fin_cases i
  · change -(P 0).2 - -(P 1).2 + -(P 2).2 - -(P 3).2 = 0; linarith
  · change (P 0).1 - (P 1).1 + (P 2).1 - (P 3).1 = 0; linarith
  · change (-(P 3).2 - -(P 0).2) + ((P 1).1 - (P 0).1) = 0; linarith
  · change ((P 3).1 - (P 0).1) - (-(P 1).2 - -(P 0).2) = 0; linarith

/-- **Proposition 1.2 (2b) (Rotation Obstruction / Trap B)**:
On any square `P` (`F P = 0`), the purely concentric-circle tangent Jacobian matrix
`squareMatrix (fun k => rot90 (P k))` is singular, because `(1, 1, 1, 1)` lies in its kernel. -/
theorem det_coil_eq_zero_of_isSquare (P : Quad) (hP : IsSquare P) :
    (squareMatrix (fun k => rot90 (P k))).det = 0 :=
  det_radial_eq_zero_of_isSquare (fun k => rot90 (P k)) (isSquare_rot90 P hP)

/-- Corollary: scaling the radial or tangential vectors on a square (e.g. normalizing to unit
vectors `e_r(θ_k)` or `e_θ(θ_k)`) still yields determinant `0`. -/
theorem det_unit_radial_eq_zero_of_isSquare (P : Quad) (c : Fin 4 → ℝ) (hP : IsSquare P) :
    (squareMatrix (fun k => c k • P k)).det = 0 := by
  rw [det_squareMatrix_smul, det_radial_eq_zero_of_isSquare P hP, mul_zero]

theorem det_unit_coil_eq_zero_of_isSquare (P : Quad) (c : Fin 4 → ℝ) (hP : IsSquare P) :
    (squareMatrix (fun k => c k • rot90 (P k))).det = 0 := by
  rw [det_squareMatrix_smul, det_coil_eq_zero_of_isSquare P hP, mul_zero]

/-- Continuous linear map induced by left multiplication by any `4 × 4` matrix. -/
def mulVecCLM (M : Matrix (Fin 4) (Fin 4) ℝ) : Vec4 →L[ℝ] Vec4 :=
  (Matrix.mulVecLin M).mkContinuous (4 * (Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin 4 × Fin 4 => |M p.1 p.2|))) (by
    intro s
    set B := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 4 × Fin 4 => |M p.1 p.2|)
    have hB0 : 0 ≤ B := le_trans (abs_nonneg (M 0 0))
      (Finset.le_sup' (fun p : Fin 4 × Fin 4 => |M p.1 p.2|) (Finset.mem_univ (0, 0)))
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    change |∑ j : Fin 4, M i j * s j| ≤ 4 * B * ‖s‖
    calc |∑ j : Fin 4, M i j * s j|
        ≤ ∑ j : Fin 4, |M i j * s j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 4, |M i j| * |s j| := by simp [abs_mul]
      _ ≤ ∑ _j : Fin 4, B * ‖s‖ := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hMij : |M i j| ≤ B :=
            Finset.le_sup' (fun p : Fin 4 × Fin 4 => |M p.1 p.2|) (Finset.mem_univ (i, j))
          have hsj : |s j| ≤ ‖s‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm s j
          exact mul_le_mul hMij hsj (abs_nonneg _) hB0
      _ = 4 * B * ‖s‖ := by simp [Finset.sum_const, mul_assoc])

lemma mulVecCLM_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (s : Vec4) :
    mulVecCLM M s = M.mulVec s := rfl

/-- Operator norm bound for `mulVecCLM M` in terms of entrywise bound `B`. -/
theorem norm_mulVecCLM_le (M : Matrix (Fin 4) (Fin 4) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j, |M i j| ≤ B) :
    ‖mulVecCLM M‖ ≤ 4 * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro s
  rw [mulVecCLM_apply, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  change |∑ j : Fin 4, M i j * s j| ≤ 4 * B * ‖s‖
  calc |∑ j : Fin 4, M i j * s j|
      ≤ ∑ j : Fin 4, |M i j * s j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 4, |M i j| * |s j| := by simp [abs_mul]
    _ ≤ ∑ _j : Fin 4, B * ‖s‖ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hsj : |s j| ≤ ‖s‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm s j
        exact mul_le_mul (hM i j) hsj (abs_nonneg _) hB
    _ = 4 * B * ‖s‖ := by simp [Finset.sum_const, mul_assoc]

/-- Invertibility of `L_op u` as a `ContinuousLinearEquiv` whenever `det (squareMatrix u) ≠ 0`. -/
noncomputable def L_op_equiv (u : Quad) (hdet : (squareMatrix u).det ≠ 0) : Vec4 ≃L[ℝ] Vec4 where
  toLinearEquiv :=
    { toFun := L_op u
      invFun := mulVecCLM (squareMatrix u)⁻¹
      map_add' := map_add (L_op u)
      map_smul' := map_smul (L_op u)
      left_inv := fun s => by
        simp only [mulVecCLM_apply, L_op_eq_mulVec, Matrix.mulVec_mulVec]
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
      right_inv := fun s => by
        simp only [mulVecCLM_apply, L_op_eq_mulVec, Matrix.mulVec_mulVec]
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec] }
  continuous_toFun := (L_op u).continuous
  continuous_invFun := (mulVecCLM (squareMatrix u)⁻¹).continuous

lemma L_op_equiv_toCLM (u : Quad) (hdet : (squareMatrix u).det ≠ 0) :
    (L_op_equiv u hdet : Vec4 →L[ℝ] Vec4) = L_op u := by
  ext s i; rfl

lemma L_op_equiv_symm_toCLM (u : Quad) (hdet : (squareMatrix u).det ≠ 0) :
    ((L_op_equiv u hdet).symm : Vec4 →L[ℝ] Vec4) = mulVecCLM (squareMatrix u)⁻¹ := by
  ext s i; rfl

/-- Elementary entrywise bound on the adjugate of a `4 × 4` matrix:
if `|M i j| ≤ K` for all `i, j`, then `|M.adjugate i j| ≤ 6 * K ^ 3`. -/
theorem abs_adjugate_fin4_le (M : Matrix (Fin 4) (Fin 4) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ i j, |M i j| ≤ K) (i j : Fin 4) :
    |M.adjugate i j| ≤ 6 * K ^ 3 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  set N := M.updateRow j (Pi.single i 1)
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      |Equiv.Perm.sign σ • ∏ k : Fin 4, N (σ k) k| ≤
        if σ i = j then K ^ 3 else 0 := by
    intro σ
    have habs_sign : |Equiv.Perm.sign σ • ∏ k : Fin 4, N (σ k) k| = |∏ k : Fin 4, N (σ k) k| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [habs_sign]
    by_cases hσ : σ i = j
    · rw [ite_eq_left hσ]
      rw [Finset.abs_prod]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi : |N (σ i) i| = 1 := by
        simp [N, hσ]
      rw [hi, one_mul]
      have hprod : ∏ k ∈ Finset.univ.erase i, |N (σ k) k| ≤ ∏ _k ∈ Finset.univ.erase i, K := by
        gcongr with k hk
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        have hσk : σ k ≠ j := by
          intro heq
          exact hki (σ.injective (heq.trans hσ.symm))
        have hN : N (σ k) k = M (σ k) k := by
          simp [N, Matrix.updateRow_ne hσk]
        rw [hN]
        exact hM (σ k) k
      have hcard : (Finset.univ.erase i : Finset (Fin 4)).card = 3 := by
        simp
      simpa [Finset.prod_const, hcard] using hprod
    · rw [ite_eq_right hσ]
      have hzero : ∏ k : Fin 4, N (σ k) k = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm j))
        have hneq : σ.symm j ≠ i := by
          intro heq
          exact hσ (by rw [← heq, Equiv.apply_symm_apply])
        simp [N, Pi.single_eq_of_ne hneq]
      simp [hzero]
  have hcount : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ i = j)).card = 6 := by
    fin_cases i <;> fin_cases j <;> decide
  calc |∑ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ • ∏ k : Fin 4, N (σ k) k|
      ≤ ∑ σ : Equiv.Perm (Fin 4), |Equiv.Perm.sign σ • ∏ k : Fin 4, N (σ k) k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin 4), (if σ i = j then K ^ 3 else 0) :=
        Finset.sum_le_sum (fun σ _ => hterm σ)
    _ = ((Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ i = j)).card : ℝ) * K ^ 3 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ = 6 * K ^ 3 := by rw [hcount]; norm_num

/-- **Cramer's rule operator norm bound** for `(L_op_equiv u hdet).symm`:
if `‖u‖ ≤ B` and `det (squareMatrix u) ≠ 0`, then `‖L(u)⁻¹‖_op ≤ 192 * B ^ 3 / |det L(u)|`. -/
theorem norm_L_op_equiv_symm_le_cramer (u : Quad) (hdet : (squareMatrix u).det ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) (hu : ‖u‖ ≤ B) :
    ‖((L_op_equiv u hdet).symm : Vec4 →L[ℝ] Vec4)‖ ≤
      192 * B ^ 3 / |(squareMatrix u).det| := by
  rw [L_op_equiv_symm_toCLM]
  have hM : ∀ i j, |(squareMatrix u) i j| ≤ 2 * B := by
    intro i j
    have h01 : |(u 0).1| ≤ B := (abs_fst_le_norm (u 0)).trans ((norm_le_pi_norm u 0).trans hu)
    have h02 : |(u 0).2| ≤ B := (abs_snd_le_norm (u 0)).trans ((norm_le_pi_norm u 0).trans hu)
    have h11 : |(u 1).1| ≤ B := (abs_fst_le_norm (u 1)).trans ((norm_le_pi_norm u 1).trans hu)
    have h12 : |(u 1).2| ≤ B := (abs_snd_le_norm (u 1)).trans ((norm_le_pi_norm u 1).trans hu)
    have h21 : |(u 2).1| ≤ B := (abs_fst_le_norm (u 2)).trans ((norm_le_pi_norm u 2).trans hu)
    have h22 : |(u 2).2| ≤ B := (abs_snd_le_norm (u 2)).trans ((norm_le_pi_norm u 2).trans hu)
    have h31 : |(u 3).1| ≤ B := (abs_fst_le_norm (u 3)).trans ((norm_le_pi_norm u 3).trans hu)
    have h32 : |(u 3).2| ≤ B := (abs_snd_le_norm (u 3)).trans ((norm_le_pi_norm u 3).trans hu)
    fin_cases i <;> fin_cases j <;> simp [squareMatrix]
    all_goals first
      | linarith
      | (have := abs_sub (-(u 0).1) (u 0).2; rw [abs_neg] at this; linarith)
      | (have := abs_sub (u 0).1 (u 0).2; linarith)
  have hinv : ∀ i j, |(squareMatrix u)⁻¹ i j| ≤ 48 * B ^ 3 / |(squareMatrix u).det| := by
    intro i j
    have hentry : (squareMatrix u)⁻¹ i j = (squareMatrix u).det⁻¹ * (squareMatrix u).adjugate i j := by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hentry, abs_mul, abs_inv]
    have hadj := abs_adjugate_fin4_le (squareMatrix u) (by positivity) hM i j
    have h6 : 6 * (2 * B) ^ 3 = 48 * B ^ 3 := by ring
    rw [h6] at hadj
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hadj (inv_nonneg.2 (abs_nonneg _))
  have hbound := norm_mulVecCLM_le (squareMatrix u)⁻¹ (by positivity) hinv
  have h192 : 4 * (48 * B ^ 3 / |(squareMatrix u).det|) = 192 * B ^ 3 / |(squareMatrix u).det| := by
    ring
  linarith

end ToeplitzPicket
