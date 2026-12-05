module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Friedland, Assaf Naor, Pierre Youssef,
   "On the Banach--Mazur radius of $\ell_\infty^n$", arXiv:2608.21112,
   https://arxiv.org/abs/2608.21112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MinkowskiNorm
public import Papers.arxiv_2608_21112.DetMaximizer
public import Papers.arxiv_2608_21112.OptimizationLemma

/-!
# Main Theorem: $\mathscr{R}_{\mathrm{BM}}(\ell_\infty^n) \lesssim n^{2/3}$

This module combines Lemma 2 (`OptimizationLemma.lean`) and the determinant-maximizer operator
norm bound from Section 3 (`DetMaximizer.lean`) to prove Theorem 1 of Friedland, Naor, and Youssef,
*On the Banach--Mazur radius of $\ell_\infty^n$* (`arXiv:2608.21112`):

* `banachMazurDist_piLp_one_le_of_detMaximizer` (Equation (7)),
* `banachMazurDist_piLp_one_le_of_pos` (the parametric bound $\sqrt{n}/t^{1/4} + n\sqrt{t}$),
* `banachMazurDist_piLp_one_le` and `banachMazurDist_piLp_top_le`:
  $d_{\mathrm{BM}}(\ell_1^n, \mathbf{X}) \le 2 n^{2/3}$ and
  $d_{\mathrm{BM}}(\ell_\infty^n, \mathbf{X}) \le 2 n^{2/3}$ for every $n$-dimensional real normed
  space $\mathbf{X}$,
* `banachMazurRadius_piLp_top_le` and `theorem_main` (Theorem 1):
  $\mathscr{R}_{\mathrm{BM}}(\ell_\infty^n) \le 2 n^{2/3}$ for every $n \in \mathbb{N}$,
* `exists_parallelepiped_sandwich`: the equivalent geometric parallelepiped-approximation theorem
  from the Introduction, proving that every origin-symmetric convex body $K \subset \mathbb{R}^n$
  admits an origin-symmetric parallelepiped $\mathcal{P} \subseteq K \subseteq (2 n^{2/3})
  \mathcal{P}$.
-/

public section

open scoped BigOperators RealInnerProductSpace Matrix Pointwise
open Set

namespace Papers.arxiv_2608_21112

section ParametricBound

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For any $t \ge 0$ and any positive definite matrix
$A \in \Lambda_{\mathbf{X}} + t\,\mathrm{conv}\,\Sigma_{\mathbf{X}}$ (in particular, the
determinant maximizer $A_t$),
$$d_{\mathrm{BM}}(\ell_1^n, \mathbf{X}) \le
  \|A^{-1/2}\|_{\mathbf{X} \to \ell_2^n} + t \|A^{-1/2}\|_{\mathbf{X} \to \ell_2^n}^2.$$ -/
theorem banachMazurDist_piLp_one_le_of_detMaximizer (hn : 0 < n)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) {t : ℝ} (ht : 0 ≤ t)
    {A : Matrix (Fin n) (Fin n) ℝ} (hmem : A ∈ feasibleSet e t) (hPD : A.PosDef) :
    TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) X ≤
      invSqrtOpNorm e hPD + t * invSqrtOpNorm e hPD ^ 2 :=
  (banachMazurDist_piLp_one_le_ogParam_mul_sqrt hn e).trans
    (ogParam_mul_sqrt_le_of_mem_feasibleSet hn e ht hPD hmem)

/-- Parametric Banach–Mazur bound from Section 1 (line 351): for every $t > 0$,
$$d_{\mathrm{BM}}(\ell_1^n, \mathbf{X}) \le \frac{\sqrt{n}}{t^{1/4}} + n \sqrt{t}.$$ -/
theorem banachMazurDist_piLp_one_le_of_pos (hn : 0 < n)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) {t : ℝ} (ht : 0 < t) :
    TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) X ≤
      Real.sqrt (n : ℝ) / t ^ ((1 : ℝ) / 4) + (n : ℝ) * Real.sqrt t := by
  have h1 : TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) X ≤
      kappaParam e t + t * kappaParam e t ^ 2 :=
    (banachMazurDist_piLp_one_le_ogParam_mul_sqrt hn e).trans
      (ogParam_mul_sqrt_le_kappaParam hn e ht.le)
  have hk : kappaParam e t ≤ Real.sqrt (n : ℝ) / t ^ ((1 : ℝ) / 4) :=
    kappaParam_le_of_pos hn e ht
  have hk_nn : 0 ≤ kappaParam e t := kappaParam_nonneg e t
  have hsq : kappaParam e t ^ 2 ≤ (Real.sqrt (n : ℝ) / t ^ ((1 : ℝ) / 4)) ^ 2 :=
    sq_le_sq' (by linarith [Real.sqrt_nonneg (n : ℝ), Real.rpow_nonneg ht.le ((1 : ℝ) / 4)]) hk
  have hterm2 : t * (Real.sqrt (n : ℝ) / t ^ ((1 : ℝ) / 4)) ^ 2 = (n : ℝ) * Real.sqrt t := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← Real.rpow_natCast (t ^ ((1 : ℝ) / 4)) 2,
      ← Real.rpow_mul ht.le, Real.sqrt_eq_rpow]
    have hexp : ((1 : ℝ) / 4) * (2 : ℕ) = (1 : ℝ) / 2 := by norm_num
    rw [hexp]
    have hpos : 0 < t ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos ht _
    have hmul : t ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2) = t := by
      rw [← Real.rpow_add ht]
      norm_num
    field_simp [hpos.ne']
    nlinarith [hmul]
  calc TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) X
      ≤ kappaParam e t + t * kappaParam e t ^ 2 := h1
    _ ≤ Real.sqrt (n : ℝ) / t ^ ((1 : ℝ) / 4) +
          t * (Real.sqrt (n : ℝ) / t ^ ((1 : ℝ) / 4)) ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hsq ht.le]
    _ = Real.sqrt (n : ℝ) / t ^ ((1 : ℝ) / 4) + (n : ℝ) * Real.sqrt t := by rw [hterm2]

end ParametricBound

section MainBound

universe u

/-- Explicit $2 n^{2/3}$ Banach–Mazur distance bound to $\ell_1^n$ for every $n$-dimensional real
normed space `X`. -/
theorem banachMazurDist_piLp_one_le (n : ℕ) (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hiso : Nonempty (X ≃L[ℝ] PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) X ≤
      2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨T⟩ := hiso
    have hsub : Subsingleton (PiLp 1 (fun _ : Fin 0 ↦ ℝ)) := inferInstance
    have h0 : (T.symm : PiLp 1 (fun _ : Fin 0 ↦ ℝ) →L[ℝ] X) = 0 := Subsingleton.elim _ _
    have hbm : TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin 0 ↦ ℝ)) X ≤ 0 := by
      calc TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin 0 ↦ ℝ)) X
          ≤ ‖(T.symm : PiLp 1 (fun _ : Fin 0 ↦ ℝ) →L[ℝ] X)‖ *
              ‖(T : X →L[ℝ] PiLp 1 (fun _ : Fin 0 ↦ ℝ))‖ := TauCeti.banachMazurDist_le T.symm
        _ = 0 := by simp [h0]
    have hrhs : (0 : ℝ) ≤ 2 * ((0 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    exact hbm.trans hrhs
  · obtain ⟨T⟩ := hiso
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X :=
      (PiLp.idCLE ℝ (Fin n) 2 1).trans T.symm
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    let t : ℝ := (n : ℝ) ^ (-(2 : ℝ) / 3)
    have ht : 0 < t := Real.rpow_pos_of_pos hnpos _
    have hparam := banachMazurDist_piLp_one_le_of_pos hn e ht
    have hterm1 : Real.sqrt (n : ℝ) / t ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [Real.sqrt_eq_rpow, show t ^ ((1 : ℝ) / 4) = (n : ℝ) ^ ((-(2 : ℝ) / 3) * ((1 : ℝ) / 4))
        from (Real.rpow_mul hnpos.le _ _).symm, ← Real.rpow_sub hnpos]
      congr 1
      norm_num
    have hterm2 : (n : ℝ) * Real.sqrt t = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      calc (n : ℝ) * Real.sqrt t
          = (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (-(2 : ℝ) / 3)) ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_one, Real.sqrt_eq_rpow]
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((-(2 : ℝ) / 3) * ((1 : ℝ) / 2)) := by
              rw [← Real.rpow_mul hnpos.le]
        _ = (n : ℝ) ^ ((1 : ℝ) + (-(2 : ℝ) / 3) * ((1 : ℝ) / 2)) :=
              (Real.rpow_add hnpos _ _).symm
        _ = (n : ℝ) ^ ((2 : ℝ) / 3) := by congr 1; norm_num
    calc TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) X
        ≤ Real.sqrt (n : ℝ) / t ^ ((1 : ℝ) / 4) + (n : ℝ) * Real.sqrt t := hparam
      _ = (n : ℝ) ^ ((2 : ℝ) / 3) + (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [hterm1, hterm2]
      _ = 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by ring

/-- Explicit $2 n^{2/3}$ Banach–Mazur distance bound to $\ell_\infty^n$ for every $n$-dimensional
real normed space `X` (deduced by duality from $\ell_1^n$). -/
theorem banachMazurDist_piLp_top_le (n : ℕ) (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hiso : Nonempty (X ≃L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ))) :
    TauCeti.banachMazurDist ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) X ≤
      2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨T⟩ := hiso
  have : FiniteDimensional ℝ X := T.symm.toLinearEquiv.finiteDimensional
  have hdual : TauCeti.banachMazurDist ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) X =
      TauCeti.banachMazurDist ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) (StrongDual ℝ X) := by
    rw [← TauCeti.banachMazurDist_strongDual_eq (𝕜 := ℝ),
      (piLpOneEquivStrongDualPiLpTop n).banachMazurDist_congr_left]
  rw [hdual]
  have hiso1 : Nonempty (StrongDual ℝ X ≃L[ℝ] PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
    ⟨T.symm.strongDualEquiv.trans (piLpOneEquivStrongDualPiLpTop n).symm.toContinuousLinearEquiv⟩
  exact banachMazurDist_piLp_one_le n (StrongDual ℝ X) hiso1

/-- Explicit upper bound $\mathscr{R}_{\mathrm{BM}}(\ell_1^n) \le 2 n^{2/3}$ for all
$n \in \mathbb{N}$. -/
theorem banachMazurRadius_piLp_one_le (n : ℕ) :
    banachMazurRadius (PiLp 1 (fun _ : Fin n ↦ ℝ)) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) :=
  banachMazurRadius_le fun X _ _ hiso ↦ banachMazurDist_piLp_one_le n X hiso

/-- Explicit upper bound $\mathscr{R}_{\mathrm{BM}}(\ell_\infty^n) \le 2 n^{2/3}$ for all
$n \in \mathbb{N}$. -/
theorem banachMazurRadius_piLp_top_le (n : ℕ) :
    banachMazurRadius (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [banachMazurRadius_piLp_top_eq_piLp_one]
  exact banachMazurRadius_piLp_one_le n

/-- **Theorem 1** (`thm:main`) of Friedland, Naor, and Youssef (`arXiv:2608.21112`):
$$\mathscr{R}_{\mathrm{BM}}(\ell_\infty^n) \lesssim n^{2/3} \qquad \text{for every }
  n \in \mathbb{N}.$$ -/
theorem theorem_main :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      banachMazurRadius (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3) :=
  ⟨2, two_pos, banachMazurRadius_piLp_top_le⟩

end MainBound

section ParallelepipedSqueezing

/-- The standard unit hypercube $[-1, 1]^n \subset \mathbb{R}^n$. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i : Fin n, |x i| ≤ 1}

@[simp]
theorem mem_unitCube_iff (n : ℕ) (x : Fin n → ℝ) :
    x ∈ unitCube n ↔ ∀ i : Fin n, |x i| ≤ 1 := by
  rfl

/-- Geometric parallelepiped-approximation form of Theorem 1: every origin-symmetric convex body
$K \subset \mathbb{R}^n$ ($n \ge 1$) admits an origin-symmetric parallelepiped
$\mathcal{P} = T([-1, 1]^n)$ ($T \in \mathrm{GL}_n(\mathbb{R})$) satisfying
$\mathcal{P} \subseteq K \subseteq (2 n^{2/3}) \mathcal{P}$. -/
theorem exists_parallelepiped_sandwich {n : ℕ} (hn : 0 < n) {K : Set (Fin n → ℝ)}
    (hK : Convex.IsCenteredSymmetricConvexBody K) :
    ∃ T : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      T '' unitCube n ⊆ K ∧ K ⊆ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) • (T '' unitCube n) := by
  let M := Convex.MinkowskiNormedSpace K hK
  let eM : M ≃L[ℝ] (Fin n → ℝ) := Convex.MinkowskiNormedSpace.continuousLinearEquiv K hK
  let cleTop : M ≃L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ) :=
    eM.trans (WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
  have hbm : TauCeti.banachMazurDist ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) M ≤
      2 * (n : ℝ) ^ ((2 : ℝ) / 3) :=
    banachMazurDist_piLp_top_le n M ⟨cleTop⟩
  obtain ⟨S, hS_eq⟩ := TauCeti.exists_norm_mul_norm_symm_eq_banachMazurDist
    (𝕜 := ℝ) (E := PiLp ⊤ (fun _ : Fin n ↦ ℝ)) (F := M) ⟨cleTop.symm⟩
  have hS_pos : 0 < ‖(S : PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] M)‖ := by
    let i0 : Fin n := ⟨0, hn⟩
    let u0 : PiLp ⊤ (fun _ : Fin n ↦ ℝ) := PiLp.single ⊤ i0 (1 : ℝ)
    have hu0 : u0 ≠ 0 := by
      intro h0
      have := congr_arg (fun v : PiLp ⊤ (fun _ : Fin n ↦ ℝ) ↦ v i0) h0
      simp [u0] at this
    have hSu0 : S u0 ≠ 0 := fun h ↦ hu0 (S.injective (h.trans (map_zero S).symm))
    have h1 : ‖S u0‖ ≤ ‖(S : PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] M)‖ * ‖u0‖ :=
      ContinuousLinearMap.le_opNorm (S : PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] M) u0
    have hpos : 0 < ‖S u0‖ := norm_pos_iff.2 hSu0
    have hu_pos : 0 < ‖u0‖ := norm_pos_iff.2 hu0
    nlinarith
  let r : ℝ := ‖(S : PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] M)‖
  have hr_ne : r ≠ 0 := hS_pos.ne'
  let S' : PiLp ⊤ (fun _ : Fin n ↦ ℝ) ≃L[ℝ] M :=
    { toLinearEquiv :=
        { toFun := fun u ↦ r⁻¹ • S u
          invFun := fun y ↦ r • S.symm y
          left_inv := fun u ↦ by
            dsimp only
            rw [map_smul, S.symm_apply_apply, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
          right_inv := fun y ↦ by
            dsimp only
            rw [map_smul, S.apply_symm_apply, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
          map_add' := fun u v ↦ by rw [map_add, smul_add]
          map_smul' := fun c u ↦ by rw [map_smul, smul_comm]; rfl }
      continuous_toFun := S.continuous.const_smul r⁻¹
      continuous_invFun := S.symm.continuous.const_smul r }
  have hS'_norm : ‖(S' : PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] M)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul]
    change ‖r⁻¹ • S u‖ ≤ ‖u‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hS_pos)]
    have hle := ContinuousLinearMap.le_opNorm (S : PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] M) u
    calc r⁻¹ * ‖S u‖ ≤ r⁻¹ * (r * ‖u‖) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.2 hS_pos).le
      _ = ‖u‖ := by rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
  have hS'_inv_norm : ‖(S'.symm : M →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ))‖ ≤
      2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    refine (ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg (S : PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] M))
        (norm_nonneg (S.symm : M →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ)))) fun y ↦ ?_).trans
      (hS_eq.le.trans hbm)
    change ‖r • S.symm y‖ ≤ r * ‖(S.symm : M →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ))‖ * ‖y‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hS_pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_opNorm (S.symm : M →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ)) y)
      hS_pos.le
  let T : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    ((WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.trans S').trans eM
  refine ⟨T, ?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    have hx_norm : ‖WithLp.toLp ⊤ x‖ ≤ 1 := by
      rw [PiLp.norm_eq_ciSup]
      exact Real.iSup_le (fun i ↦ by simpa [Real.norm_eq_abs] using hx i) zero_le_one
    have hle : ‖(S' : PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] M) (WithLp.toLp ⊤ x)‖ ≤ 1 := by
      calc ‖(S' : PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] M) (WithLp.toLp ⊤ x)‖
          ≤ ‖(S' : PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] M)‖ * ‖WithLp.toLp ⊤ x‖ :=
            ContinuousLinearMap.le_opNorm
              (S' : PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] M) (WithLp.toLp ⊤ x)
        _ ≤ 1 * 1 := mul_le_mul hS'_norm hx_norm (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hmem : S' (WithLp.toLp ⊤ x) ∈ Metric.closedBall (0 : M) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hle
    exact (Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff.1 hmem)
  · intro y hy
    let R : ℝ := 2 * (n : ℝ) ^ ((2 : ℝ) / 3)
    have hRpos : 0 < R := by
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      exact mul_pos two_pos (Real.rpow_pos_of_pos hnpos _)
    let yM : M := Convex.MinkowskiNormedSpace.toMinkowski K hK y
    have hy_norm : ‖yM‖ ≤ 1 := by
      have hmem : yM ∈ Metric.closedBall (0 : M) 1 :=
        Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff.2 (by simpa [yM] using hy)
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    let u : PiLp ⊤ (fun _ : Fin n ↦ ℝ) := S'.symm yM
    have hu_norm : ‖u‖ ≤ R := by
      calc ‖u‖ ≤ ‖(S'.symm : M →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ))‖ * ‖yM‖ :=
            ContinuousLinearMap.le_opNorm
              (S'.symm : M →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ)) yM
        _ ≤ R * 1 := mul_le_mul hS'_inv_norm hy_norm (norm_nonneg _) hRpos.le
        _ = R := mul_one R
    refine ⟨R⁻¹ • y, ⟨R⁻¹ • WithLp.ofLp u, ?_, ?_⟩, ?_⟩
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hRpos)]
      have hi : |u i| ≤ R := (PiLp.norm_apply_le u i).trans hu_norm
      calc R⁻¹ * |u i| ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hi (inv_pos.2 hRpos).le
        _ = 1 := inv_mul_cancel₀ hRpos.ne'
    · have hTu : T (WithLp.ofLp u) = y := by
        change eM (S' (S'.symm yM)) = y
        rw [S'.apply_symm_apply, Convex.MinkowskiNormedSpace.continuousLinearEquiv_apply]
        exact Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski (K := K) (hK := hK) y
      rw [map_smul, hTu]
    · dsimp only
      change R • (R⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]

end ParallelepipedSqueezing

end Papers.arxiv_2608_21112
