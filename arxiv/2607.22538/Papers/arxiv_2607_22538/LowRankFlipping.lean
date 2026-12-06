module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghan Wu, Pengcheng Xie, "Low-Rank KKT
   Updates and a Parallel Flipping Mechanism for Model-Based Derivative-Free Optimization",
   arXiv:2607.22538 (v1), https://arxiv.org/abs/2607.22538. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22538.LeastNormModel
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Tactic.FinCases

/-!
# Low-Rank KKT Perturbations, Axis-Flipping Mechanism, and Rank-2 Inverse Updates

Formalization of Section 3 ("Low-Rank Updates of KKT System") of Donghan Wu and Pengcheng Xie,
*Low-Rank KKT Updates and a Parallel Flipping Mechanism for Model-Based Derivative-Free
Optimization* (`arXiv:2607.22538`).

## Main declarations

- **Single-point replacement (`§3.1`)**: `Papers.arxiv_2607_22538.singleReplace`,
  `Papers.arxiv_2607_22538.singleReplacePerturbVec`,
  `Papers.arxiv_2607_22538.kktMatrix_singleReplace_sub_eq_rank2`,
  `Papers.arxiv_2607_22538.rank_kktMatrix_singleReplace_sub_le`.
- **Coordinate axis flipping & Theorem 1 (`§3.1`)**:
  `Papers.arxiv_2607_22538.flipCoord`, `Papers.arxiv_2607_22538.flipPerturbVec`,
  `Papers.arxiv_2607_22538.geomMatrix_shift_eq_iff`,
  `Papers.arxiv_2607_22538.alt_branch_discriminant_neg`,
  `Papers.arxiv_2607_22538.alt_branch_no_real_root`,
  `Papers.arxiv_2607_22538.geomMatrix_shift_self_basis_iff`,
  `Papers.arxiv_2607_22538.geomMatrix_flipCoord`,
  `Papers.arxiv_2607_22538.kktMatrix_flipCoord_sub_eq_rank2`,
  `Papers.arxiv_2607_22538.flipCoord_kktMatrix_mulVec_basis`,
  `Papers.arxiv_2607_22538.flipDiagMatrix`,
  `Papers.arxiv_2607_22538.kktMatrix_flipCoord_eq_conj`,
  `Papers.arxiv_2607_22538.isUnit_kktMatrix_flipCoord_iff`,
  `Papers.arxiv_2607_22538.kktMatrix_flipCoord_inv_eq`,
  `Papers.arxiv_2607_22538.rank_kktMatrix_flipCoord_sub_le`,
  `Papers.arxiv_2607_22538.rank_kktMatrix_flipCoord_sub_eq_two_iff`,
  `Papers.arxiv_2607_22538.rank_kktMatrix_flipCoord_sub_eq_two_of_isUnit`,
  `Papers.arxiv_2607_22538.rank_kktMatrix_flipCoord_sub_eq_zero_of_forall_eq_zero`,
  `Papers.arxiv_2607_22538.theorem1_flipCoord_rank2`.
- **Rank-2 Sherman–Morrison–Woodbury inverse updating (`§3.2`)**:
  `Papers.arxiv_2607_22538.rank2PowAlpha`, `Papers.arxiv_2607_22538.rank2PowBeta`,
  `Papers.arxiv_2607_22538.rank2PowTau`, `Papers.arxiv_2607_22538.rank2PowSigma`,
  `Papers.arxiv_2607_22538.rank2UpdateCol`,
  `Papers.arxiv_2607_22538.rank2UpdateCol_eq_inv_of_sigma_ne_zero`,
  `Papers.arxiv_2607_22538.rank2UpdateCol_eq_inv_of_isUnit`,
  `Papers.arxiv_2607_22538.rank2UpdateCol_flipCoord_eq`,
  `Papers.arxiv_2607_22538.rank2PerturbDelta`,
  `Papers.arxiv_2607_22538.rank2UpdatePerturb`,
  `Papers.arxiv_2607_22538.rank2UpdatePerturb_eq_inv`,
  `Papers.arxiv_2607_22538.rank2UpdateCol_eq_pertVec_mismatch_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2607.22538v1`, Section 3):
  - Single-point replacement (`main.tex:130`): `kktMatrix_singleReplace_sub_eq_rank2`,
    `rank_kktMatrix_singleReplace_sub_le`.
  - Theorem 1 (`main.tex:131–156`): `geomMatrix_shift_eq_iff`,
    `alt_branch_discriminant_neg`, `alt_branch_no_real_root`, `geomMatrix_shift_self_basis_iff`,
    `geomMatrix_flipCoord`, `kktMatrix_flipCoord_sub_eq_rank2`, `flipCoord_kktMatrix_mulVec_basis`,
    `rank_kktMatrix_flipCoord_sub_eq_two_iff`, `rank_kktMatrix_flipCoord_sub_eq_two_of_isUnit`,
    `rank_kktMatrix_flipCoord_sub_eq_zero_of_forall_eq_zero`, `theorem1_flipCoord_rank2`.
  - Eq. (5) (`main.tex:150–155`) & Eq. (6) (`main.tex:160–168`):
    `rank2UpdateCol_eq_inv_of_sigma_ne_zero`, `rank2UpdateCol_flipCoord_eq`,
    `rank2UpdatePerturb_eq_inv`, and `rank2UpdateCol_eq_pertVec_mismatch_counterexample`.

## Formalization Notes

1. **Vector `w` in Section 3.2 Eq. (6)**: In `arXiv:2607.22538v1`, Eq. (6) (`main.tex:161–168`)
   is written immediately after Eq. (5) (`main.tex:150–155`) as if `w` in Eq. (6) were the
   perturbation vector `w_Δ` from Eq. (5) (`k`-th column of `ΔW` with `k`-th diagonal halved). In
   fact, Powell's column-replacement formula Eq. (6) requires `w` to be the `k`-th column of the
   *new* matrix `W_new = W + ΔW`, whereas for a general perturbation vector `u`
   (`ΔW = e_k uᵀ + u e_kᵀ`), the 2×2 Sherman–Morrison–Woodbury formula uses
   `δ = (1 + e_kᵀ H u)² - (e_kᵀ H e_k)(uᵀ H u)` (`rank2UpdatePerturb_eq_inv`). Theorem
   `rank2UpdateCol_eq_pertVec_mismatch_counterexample` exhibits an explicit poised counterexample
   (`poisedPts4`, `t = 0`, `k = 5`, `σ = 4 ≠ 0`) where using `w_Δ` in Eq. (6) yields `-1 / 8`
   instead of `-1 / 2` at entry `(5, 5)`, failing to invert `kktMatrix (flipCoord poisedPts4 0)`.
2. **Nondegeneracy condition in Theorem 1**: Theorem 1 (`main.tex:131–135`) states that `ΔW` is
   strictly of Rank-2; if every point satisfies `pts i t = 0`, then `ΔW = 0` has rank `0`
   (`rank_kktMatrix_flipCoord_sub_eq_zero_of_forall_eq_zero`). Under the standing Section 2.2
   invertibility hypothesis `IsUnit (kktMatrix pts)` (`main.tex:119`), `∃ i, pts i t ≠ 0` holds
   automatically (`exists_coord_ne_zero_of_isUnit_kktMatrix`), giving strict Rank-2
   (`theorem1_flipCoord_rank2`, `rank_kktMatrix_flipCoord_sub_eq_two_of_isUnit`).
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2607_22538

/-! ### Rank-2 Symmetric Outer-Product Structure Helpers -/

section RankHelpers

private lemma add_vecMulVec_basis_eq_of {p : ℕ} (k : Fin p) (u : Fin p → ℝ) :
    vecMulVec (Pi.single k 1) u + vecMulVec u (Pi.single k 1) =
      Matrix.of fun i j ↦
        (if i = k then u j else 0) + (if j = k then u i else 0) := by
  ext i j
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.single_apply, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, eq_comm (b := k)]

private lemma rank_add_vecMulVec_le_two {p : ℕ} (k : Fin p) (u : Fin p → ℝ) :
    (vecMulVec (Pi.single k (1 : ℝ)) u + vecMulVec u (Pi.single k (1 : ℝ))).rank ≤ 2 := by
  let e : Fin p → ℝ := Pi.single k 1
  let M : Matrix (Fin p) (Fin p) ℝ := vecMulVec e u + vecMulVec u e
  have hsub :
      LinearMap.range M.mulVecLin ≤
        Submodule.span ℝ ({e, u} : Set (Fin p → ℝ)) := by
    rintro y ⟨v, rfl⟩
    change (vecMulVec e u + vecMulVec u e).mulVec v ∈
      Submodule.span ℝ ({e, u} : Set (Fin p → ℝ))
    rw [Matrix.add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  calc M.rank
      ≤ Module.finrank ℝ (Submodule.span ℝ ({e, u} : Set (Fin p → ℝ))) :=
        Submodule.finrank_mono hsub
    _ ≤ ({e, u} : Set (Fin p → ℝ)).toFinset.card := by
        simpa only [Set.coe_toFinset] using
          finrank_span_le_card (R := ℝ) (s := ({e, u} : Set (Fin p → ℝ)))
    _ ≤ 2 := by
        rw [Set.toFinset_insert, Set.toFinset_singleton]
        exact Finset.card_le_two

private lemma rank_add_vecMulVec_eq_two_of {p : ℕ} (k : Fin p) {u : Fin p → ℝ}
    (huk : u k = 0) (hu0 : u ≠ 0) :
    (vecMulVec (Pi.single k (1 : ℝ)) u + vecMulVec u (Pi.single k (1 : ℝ))).rank = 2 := by
  let e : Fin p → ℝ := Pi.single k 1
  let M : Matrix (Fin p) (Fin p) ℝ := vecMulVec e u + vecMulVec u e
  have hle : M.rank ≤ 2 := rank_add_vecMulVec_le_two k u
  obtain ⟨j, hj⟩ : ∃ j : Fin p, u j ≠ 0 := Function.ne_iff.mp hu0
  have hjk : j ≠ k := fun h ↦ hj (h ▸ huk)
  have hMe : M.mulVec e = u := by
    change (vecMulVec e u + vecMulVec u e).mulVec e = u
    rw [Matrix.add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul]
    have he_u : u ⬝ᵥ e = 0 := by simp [e, dotProduct_single, huk]
    have he_e : e ⬝ᵥ e = 1 := by simp [e, dotProduct_single]
    rw [he_u, he_e, zero_smul, one_smul, zero_add]
  have hMj : M.mulVec (Pi.single j 1) = u j • e := by
    change (vecMulVec e u + vecMulVec u e).mulVec (Pi.single j 1) = u j • e
    rw [Matrix.add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul]
    have hj_e : e ⬝ᵥ Pi.single j (1 : ℝ) = 0 := by simp [e, dotProduct_single, hjk.symm]
    have hj_u : u ⬝ᵥ Pi.single j (1 : ℝ) = u j := by simp [dotProduct_single]
    rw [hj_e, hj_u, zero_smul, add_zero]
  have he_mem : e ∈ LinearMap.range M.mulVecLin := by
    refine ⟨(u j)⁻¹ • Pi.single j (1 : ℝ), ?_⟩
    change M.mulVec ((u j)⁻¹ • Pi.single j (1 : ℝ)) = e
    rw [mulVec_smul, hMj, smul_smul, inv_mul_cancel₀ hj, one_smul]
  have hu_mem : u ∈ LinearMap.range M.mulVecLin := ⟨e, hMe⟩
  have hspan : Submodule.span ℝ ({e, u} : Set (Fin p → ℝ)) ≤ LinearMap.range M.mulVecLin := by
    rw [Submodule.span_le]
    rintro x (rfl | hx)
    · exact he_mem
    · rw [Set.mem_singleton_iff.mp hx]; exact hu_mem
  have he_ne_u : e ≠ u := fun h ↦ by
    have h0 := congr_fun h k
    simp [e, huk] at h0
  have hli : LinearIndepOn ℝ id ({e, u} : Set (Fin p → ℝ)) := by
    rw [linearIndepOn_iff]
    intro l hl hsum
    have hsupp : ∀ x, x ∈ l.support → x = e ∨ x = u := fun x hx ↦ by
      rw [Finsupp.mem_supported] at hl
      simpa using hl (Finset.mem_coe.mpr hx)
    have hcoeff : l.sum (fun x r ↦ r • x) = l e • e + l u • u := by
      rw [Finsupp.sum]
      have hsub : l.support ⊆ ({e, u} : Finset (Fin p → ℝ)) := by
        intro x hx; simp [hsupp x hx]
      rw [Finset.sum_subset hsub (fun x _ hx ↦ by
        have hnx : l x = 0 := by simpa using hx
        simp [hnx])]
      rw [Finset.sum_pair he_ne_u]
    have h0 := hcoeff.symm.trans hsum
    have hlk : (l e • e + l u • u) k = 0 := congr_fun h0 k
    have hle0 : l e = 0 := by simpa [e, huk] using hlk
    have hlj : (l e • e + l u • u) j = 0 := congr_fun h0 j
    have hlu0 : l u = 0 := by
      rw [hle0, zero_smul, zero_add] at hlj
      exact mul_eq_zero.mp hlj |>.resolve_right hj
    ext x
    rcases eq_or_ne x e with rfl | hxe
    · simpa using hle0
    · rcases eq_or_ne x u with rfl | hxu
      · simpa using hlu0
      · by_contra hnx
        rcases hsupp x (Finsupp.mem_support_iff.mpr hnx) with rfl | rfl <;> contradiction
  have hge : 2 ≤ M.rank := by
    calc 2 = ({e, u} : Set (Fin p → ℝ)).toFinset.card := by
          simp [he_ne_u]
      _ = Module.finrank ℝ (Submodule.span ℝ ({e, u} : Set (Fin p → ℝ))) :=
          (finrank_span_set_eq_card hli).symm
      _ ≤ M.rank := Submodule.finrank_mono hspan
  exact le_antisymm hle hge

end RankHelpers

/-! ### Single-Point Replacement Rank-2 Perturbation (`§3.1`) -/

section SingleReplace

/-- Replace the `t`-th interpolation point `pts t` with `xNew`. -/
def singleReplace {n m : ℕ} (pts : Fin m → Euc n) (t : Fin m) (xNew : Euc n) :
    Fin m → Euc n :=
  Function.update pts t xNew

/-- Definitional unfolding of `singleReplace`. -/
theorem singleReplace_def {n m : ℕ} (pts : Fin m → Euc n) (t : Fin m) (xNew : Euc n) :
    singleReplace pts t xNew = Function.update pts t xNew := by rfl

@[simp, grind =]
theorem singleReplace_self {n m : ℕ} (pts : Fin m → Euc n) (t : Fin m) (xNew : Euc n) :
    singleReplace pts t xNew t = xNew := by
  simp [singleReplace_def]

@[simp, grind =]
theorem singleReplace_ne {n m : ℕ} (pts : Fin m → Euc n) {t i : Fin m} (hi : i ≠ t)
    (xNew : Euc n) : singleReplace pts t xNew i = pts i := by
  simp [singleReplace_def, hi]

/-- Explicit perturbation vector `w` for replacing point `t` with `xNew`, indexed on
`Fin (m + (n + 1))` with halved diagonal at index `k = Fin.castAdd (n + 1) t`. -/
noncomputable def singleReplacePerturbVec {n m : ℕ} (pts : Fin m → Euc n) (t : Fin m)
    (xNew : Euc n) : Fin (m + (n + 1)) → ℝ :=
  fun j ↦
    let k : Fin (m + (n + 1)) := Fin.castAdd (n + 1) t
    let diff := kktMatrix (singleReplace pts t xNew) j k - kktMatrix pts j k
    if j = k then (1 / 2 : ℝ) * diff else diff

/-- Definitional unfolding of `singleReplacePerturbVec`. -/
theorem singleReplacePerturbVec_def {n m : ℕ} (pts : Fin m → Euc n) (t : Fin m) (xNew : Euc n) :
    singleReplacePerturbVec pts t xNew = fun j ↦
      let k : Fin (m + (n + 1)) := Fin.castAdd (n + 1) t
      let diff := kktMatrix (singleReplace pts t xNew) j k - kktMatrix pts j k
      if j = k then (1 / 2 : ℝ) * diff else diff := by rfl

/-- When point `t` of `pts` is replaced by `xNew`, `W_new - W` changes exclusively in row and
column `k = Fin.castAdd (n + 1) t` and equals `e_k wᵀ + w e_kᵀ`. -/
theorem kktMatrix_singleReplace_sub_eq_rank2 {n m : ℕ} (pts : Fin m → Euc n) (t : Fin m)
    (xNew : Euc n) :
    let k : Fin (m + (n + 1)) := Fin.castAdd (n + 1) t
    let e : Fin (m + (n + 1)) → ℝ := Pi.single k 1
    let w := singleReplacePerturbVec pts t xNew
    kktMatrix (singleReplace pts t xNew) - kktMatrix pts = vecMulVec e w + vecMulVec w e := by
  intro k e w
  rw [add_vecMulVec_basis_eq_of]
  ext i j
  simp only [Matrix.sub_apply, Matrix.of_apply]
  refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun r ↦ ?_) j)
    (fun r ↦ Fin.addCases (fun b ↦ ?_) (fun s ↦ ?_) j) i
  · by_cases ha : a = t <;> by_cases hb : b = t
    · subst ha; subst hb
      simp only [k, w, singleReplacePerturbVec_def, ↓reduceIte]; ring
    · subst ha
      have hjk : Fin.castAdd (n + 1) b ≠ k := fun h ↦
        hb (Fin.ext (by simpa [k] using congrArg Fin.val h))
      simp only [k, w, singleReplacePerturbVec_def, hjk, ↓reduceIte, add_zero]
      rw [← (kktMatrix_isSymm (singleReplace pts a xNew)).apply
        (Fin.castAdd (n + 1) b) (Fin.castAdd (n + 1) a),
        ← (kktMatrix_isSymm pts).apply (Fin.castAdd (n + 1) b) (Fin.castAdd (n + 1) a)]
    · subst hb
      have hik : Fin.castAdd (n + 1) a ≠ k := fun h ↦
        ha (Fin.ext (by simpa [k] using congrArg Fin.val h))
      simp [k, w, singleReplacePerturbVec_def, hik]
    · have hik : Fin.castAdd (n + 1) a ≠ k := fun h ↦
        ha (Fin.ext (by simpa [k] using congrArg Fin.val h))
      have hjk : Fin.castAdd (n + 1) b ≠ k := fun h ↦
        hb (Fin.ext (by simpa [k] using congrArg Fin.val h))
      simp [hik, hjk, kktMatrix_apply_castAdd_castAdd, geomMatrix_apply, ha, hb]
  · have hjk : Fin.natAdd m r ≠ k := by
      intro h; have := congrArg Fin.val h; simp [k] at this; omega
    by_cases ha : a = t
    · subst ha
      simp only [k, w, singleReplacePerturbVec_def, ↓reduceIte, hjk, add_zero]
      rw [(kktMatrix_isSymm (singleReplace pts a xNew)).apply, (kktMatrix_isSymm pts).apply]
    · have hik : Fin.castAdd (n + 1) a ≠ k := fun h ↦
        ha (Fin.ext (by simpa [k] using congrArg Fin.val h))
      simp only [k, w, hik, hjk, ↓reduceIte, add_zero]
      refine Fin.cases (by simp) (fun s ↦ by simp [ha]) r
  · have hik : Fin.natAdd m r ≠ k := by
      intro h; have := congrArg Fin.val h; simp [k] at this; omega
    by_cases hb : b = t
    · subst hb
      simp [k, w, singleReplacePerturbVec_def, hik]
    · have hjk : Fin.castAdd (n + 1) b ≠ k := fun h ↦
        hb (Fin.ext (by simpa [k] using congrArg Fin.val h))
      simp only [k, w, hik, hjk, ↓reduceIte, add_zero]
      refine Fin.cases (by simp) (fun s ↦ by simp [hb]) r
  · have hik : Fin.natAdd m r ≠ k := by
      intro h; have := congrArg Fin.val h; simp [k] at this; omega
    have hjk : Fin.natAdd m s ≠ k := by
      intro h; have := congrArg Fin.val h; simp [k] at this; omega
    simp [hik, hjk]

/-- The single-point replacement perturbation `kktMatrix (singleReplace pts t xNew) - kktMatrix pts`
has matrix rank at most `2`. -/
theorem rank_kktMatrix_singleReplace_sub_le {n m : ℕ} (pts : Fin m → Euc n) (t : Fin m)
    (xNew : Euc n) :
    Matrix.rank (kktMatrix (singleReplace pts t xNew) - kktMatrix pts) ≤ 2 := by
  rw [kktMatrix_singleReplace_sub_eq_rank2]
  exact rank_add_vecMulVec_le_two _ _

end SingleReplace

/-! ### Coordinate-Axis Flipping, Theorem 1, and Congruence (`§3.1`) -/

section AxisFlipping

/-- `t`-axis flip on `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`), sending `x ↦ x - 2 x^{(t)} e_t`. -/
noncomputable def flipVec {n : ℕ} (x : Euc n) (t : Fin n) : Euc n :=
  WithLp.toLp 2 fun j ↦ if j = t then -x j else x j

/-- Definitional unfolding of `flipVec`. -/
theorem flipVec_def {n : ℕ} (x : Euc n) (t : Fin n) :
    flipVec x t = WithLp.toLp 2 fun j ↦ if j = t then -x j else x j := by rfl

@[simp, grind =]
theorem flipVec_self {n : ℕ} (x : Euc n) (t : Fin n) : flipVec x t t = -x t := by
  simp [flipVec_def]

@[simp, grind =]
theorem flipVec_ne {n : ℕ} (x : Euc n) {t j : Fin n} (hj : j ≠ t) :
    flipVec x t j = x j := by
  simp [flipVec_def, hj]

/-- Equivalence between subtracting `2 x^{(t)} e_t` and negating coordinate `t`. -/
theorem flipVec_eq_sub_smul {n : ℕ} (x : Euc n) (t : Fin n) :
    flipVec x t = x - (2 * x t) • EuclideanSpace.single t (1 : ℝ) := by
  ext j
  by_cases hj : j = t
  · subst hj; simp [flipVec_self]; ring
  · simp [hj]

/-- `t`-axis flip applied simultaneously to every point in an interpolation set `pts`. -/
noncomputable def flipCoord {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) : Fin m → Euc n :=
  fun i ↦ flipVec (pts i) t

/-- Definitional unfolding of `flipCoord`. -/
theorem flipCoord_def {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) :
    flipCoord pts t = fun i ↦ flipVec (pts i) t := by rfl

@[simp, grind =]
theorem flipCoord_apply {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) (i : Fin m) :
    flipCoord pts t i = flipVec (pts i) t := by rfl

/-- Inner-product quadratic invariance characterization:
`(1/2) * ⟨x_i + α_i d, x_j + α_j d⟩² = (1/2) * ⟨x_i, x_j⟩²` holds if and only if
the shift difference vanishes or equals `-2 * ⟨x_i, x_j⟩`. -/
theorem geomMatrix_shift_eq_iff {n : ℕ} (x_i x_j d : Euc n) (α_i α_j : ℝ) :
    (1 / 2 : ℝ) * ⟪x_i + α_i • d, x_j + α_j • d⟫_ℝ ^ 2 = (1 / 2 : ℝ) * ⟪x_i, x_j⟫_ℝ ^ 2 ↔
      α_i * α_j * ⟪d, d⟫_ℝ + α_j * ⟪x_i, d⟫_ℝ + α_i * ⟪x_j, d⟫_ℝ = 0 ∨
      α_i * α_j * ⟪d, d⟫_ℝ + α_j * ⟪x_i, d⟫_ℝ + α_i * ⟪x_j, d⟫_ℝ = -2 * ⟪x_i, x_j⟫_ℝ := by
  have hexp : ⟪x_i + α_i • d, x_j + α_j • d⟫_ℝ =
      ⟪x_i, x_j⟫_ℝ + (α_i * α_j * ⟪d, d⟫_ℝ + α_j * ⟪x_i, d⟫_ℝ + α_i * ⟪x_j, d⟫_ℝ) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm d x_j]
    ring
  rw [hexp]
  set δ := α_i * α_j * ⟪d, d⟫_ℝ + α_j * ⟪x_i, d⟫_ℝ + α_i * ⟪x_j, d⟫_ℝ
  constructor
  · intro h
    have hsq : (⟪x_i, x_j⟫_ℝ + δ) ^ 2 = ⟪x_i, x_j⟫_ℝ ^ 2 := by linarith
    have hfac : δ * (δ + 2 * ⟪x_i, x_j⟫_ℝ) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h2
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (h0 | h2)
    · rw [h0, add_zero]
    · rw [h2]; ring

/-- Discriminant inequality for the alternative diagonal branch
`α_i² + 2 α_i x_i^{(t)} + 2 ‖x_i‖² = 0`:
for any nonzero `x : Euc n`, `4 (x^{(t)})² - 8 ‖x‖² < 0`. -/
theorem alt_branch_discriminant_neg {n : ℕ} {x : Euc n} (hx : x ≠ 0) (t : Fin n) :
    4 * (x t) ^ 2 - 8 * ⟪x, x⟫_ℝ < 0 := by
  have hnorm_pos : 0 < ⟪x, x⟫_ℝ := real_inner_self_pos.mpr hx
  have hcoord_le : (x t) ^ 2 ≤ ⟪x, x⟫_ℝ := by
    rw [PiLp.inner_apply]
    have hsingle : (x t) ^ 2 = ⟪x t, x t⟫_ℝ := by simp [sq]
    have hle := Finset.single_le_sum (f := fun j : Fin n ↦ ⟪x j, x j⟫_ℝ)
      (fun j _ ↦ real_inner_self_nonneg) (Finset.mem_univ t)
    linarith
  linarith

/-- Consequently, the alternative branch equation `α² + 2 α x^{(t)} + 2 ⟨x, x⟩ = 0` has no real
roots whenever `x ≠ 0`. -/
theorem alt_branch_no_real_root {n : ℕ} {x : Euc n} (hx : x ≠ 0) (t : Fin n) (α : ℝ) :
    α ^ 2 + 2 * α * x t + 2 * ⟪x, x⟫_ℝ ≠ 0 := by
  intro hroot
  have hdisc := alt_branch_discriminant_neg hx t
  have hsq : (2 * α + 2 * x t) ^ 2 = 4 * (x t) ^ 2 - 8 * ⟪x, x⟫_ℝ := by linarith
  linarith [sq_nonneg (2 * α + 2 * x t)]

/-- Diagonal basis-shift roots: for any nonzero `x : Euc n`, coordinate `t`, and scalar `α : ℝ`,
preserving `(1 / 2) * ⟪x + α • e_t, x + α • e_t⟫² = (1 / 2) * ⟪x, x⟫²` forces
`α = 0 ∨ α = -2 * x t`. -/
theorem geomMatrix_shift_self_basis_iff {n : ℕ} {x : Euc n} (hx : x ≠ 0) (t : Fin n)
    (α : ℝ) :
    (1 / 2 : ℝ) * ⟪x + α • EuclideanSpace.single t (1 : ℝ),
        x + α • EuclideanSpace.single t (1 : ℝ)⟫_ℝ ^ 2 =
      (1 / 2 : ℝ) * ⟪x, x⟫_ℝ ^ 2 ↔ α = 0 ∨ α = -2 * x t := by
  let e : Euc n := EuclideanSpace.single t (1 : ℝ)
  have hee : ⟪e, e⟫_ℝ = 1 := by simp [e]
  have hxe : ⟪x, e⟫_ℝ = x t := by simp [e, PiLp.inner_apply]
  rw [geomMatrix_shift_eq_iff, hee, hxe]
  constructor
  · rintro (h0 | h2)
    · have hfac : α * (α + 2 * x t) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with rfl | hlin
      · exact Or.inl rfl
      · exact Or.inr (by linarith)
    · exfalso
      exact alt_branch_no_real_root hx t α (by linarith)
  · rintro (rfl | rfl)
    · exact Or.inl (by ring)
    · exact Or.inl (by ring)

/-- A `t`-axis flip leaves the geometry sub-matrix `A` identically unchanged. -/
theorem geomMatrix_flipCoord {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) :
    geomMatrix (flipCoord pts t) = geomMatrix pts := by
  ext i j
  simp only [geomMatrix_apply, flipCoord_apply]
  have hip : ⟪flipVec (pts i) t, flipVec (pts j) t⟫_ℝ = ⟪pts i, pts j⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s = t
    · subst hs; simp [flipVec_self]
    · simp [flipVec_ne _ hs]
  rw [hip]

/-- Explicit perturbation vector `w_Δ` for a `t`-axis flip, supported on the first `m` entries with
`w_Δ i = -2 * pts i t`. -/
noncomputable def flipPerturbVec {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) :
    Fin (m + (n + 1)) → ℝ :=
  Fin.addCases (fun i ↦ -2 * pts i t) (fun _ ↦ 0)

/-- Definitional unfolding of `flipPerturbVec`. -/
theorem flipPerturbVec_def {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) :
    flipPerturbVec pts t = Fin.addCases (fun i ↦ -2 * pts i t) (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem flipPerturbVec_castAdd {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) (i : Fin m) :
    flipPerturbVec pts t (Fin.castAdd (n + 1) i) = -2 * pts i t := by
  simp [flipPerturbVec_def]

@[simp, grind =]
theorem flipPerturbVec_natAdd {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) (r : Fin (n + 1)) :
    flipPerturbVec pts t (Fin.natAdd m r) = 0 := by
  simp [flipPerturbVec_def]

private lemma castAdd_ne_natAdd {m k : ℕ} (a : Fin m) (r : Fin k) :
    Fin.castAdd k a ≠ Fin.natAdd m r := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- Flipping coordinate `t` perturbs `W` strictly along row and column
`k = Fin.natAdd m t.succ` (`m + 1 + t`), with
`kktMatrix (flipCoord pts t) - kktMatrix pts = e_k w_Δᵀ + w_Δ e_kᵀ`. -/
theorem kktMatrix_flipCoord_sub_eq_rank2 {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) :
    let k : Fin (m + (n + 1)) := Fin.natAdd m t.succ
    let e : Fin (m + (n + 1)) → ℝ := Pi.single k 1
    let w := flipPerturbVec pts t
    kktMatrix (flipCoord pts t) - kktMatrix pts = vecMulVec e w + vecMulVec w e := by
  intro k e w
  rw [add_vecMulVec_basis_eq_of]
  ext i j
  simp only [Matrix.sub_apply, Matrix.of_apply]
  refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun r ↦ ?_) j)
    (fun r ↦ Fin.addCases (fun b ↦ ?_) (fun s ↦ ?_) j) i
  · have hA := congrFun₂ (geomMatrix_flipCoord pts t) a b
    have hik : Fin.castAdd (n + 1) a ≠ k := castAdd_ne_natAdd a t.succ
    have hjk : Fin.castAdd (n + 1) b ≠ k := castAdd_ne_natAdd b t.succ
    simp only [kktMatrix_apply_castAdd_castAdd, hik, ↓reduceIte, hjk, add_zero]
    rw [hA, sub_self]
  · have hik : Fin.castAdd (n + 1) a ≠ k := castAdd_ne_natAdd a t.succ
    refine Fin.cases (by simp [hik, k, w, Fin.ext_iff]) (fun s ↦ ?_) r
    by_cases hs : s = t
    · subst hs
      simp [hik, k, w, flipPerturbVec_castAdd, coordMatrix_apply_succ, flipCoord_apply,
        flipVec_self]; ring
    · have hjk : Fin.natAdd m s.succ ≠ k := fun h ↦
        hs (Fin.ext (by simpa [k] using congrArg Fin.val h))
      simp [hik, hjk, k, coordMatrix_apply_succ, flipCoord_apply, flipVec_ne _ hs]
  · have hjk : Fin.castAdd (n + 1) b ≠ k := castAdd_ne_natAdd b t.succ
    refine Fin.cases (by simp [hjk, k, w, Fin.ext_iff]) (fun s ↦ ?_) r
    by_cases hs : s = t
    · subst hs
      simp [hjk, k, w, flipPerturbVec_castAdd, coordMatrix_apply_succ, flipCoord_apply,
        flipVec_self]; ring
    · have hik : Fin.natAdd m s.succ ≠ k := fun h ↦
        hs (Fin.ext (by simpa [k] using congrArg Fin.val h))
      simp [hik, hjk, k, coordMatrix_apply_succ, flipCoord_apply, flipVec_ne _ hs]
  · simp [k, w, flipPerturbVec_natAdd]

/-- Exact column vector `(kktMatrix (flipCoord pts t)).mulVec e_k` (`k = m + 1 + t`): its entries
are `-pts i t` on `i < m` and `0` on the bottom `n + 1` coordinates. -/
theorem flipCoord_kktMatrix_mulVec_basis {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) :
    (kktMatrix (flipCoord pts t)).mulVec (Pi.single (Fin.natAdd m t.succ) 1) =
      Fin.addCases (fun i ↦ -pts i t) (fun _ ↦ 0) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) j
  · simp [kktMatrix_apply_castAdd_natAdd, coordMatrix_apply_succ, flipCoord_apply, flipVec_self]
  · simp [kktMatrix_apply_natAdd_natAdd]

/-- Diagonal sign-flip involution matrix `D_k` with `(D_k)_{k,k} = -1` and `1` elsewhere. -/
def flipDiagMatrix (p : ℕ) (k : Fin p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal fun i ↦ if i = k then -1 else 1

/-- Definitional unfolding of `flipDiagMatrix`. -/
theorem flipDiagMatrix_def (p : ℕ) (k : Fin p) :
    flipDiagMatrix p k = Matrix.diagonal fun i ↦ if i = k then -1 else 1 := by rfl

@[simp, grind =]
theorem flipDiagMatrix_mul_self (p : ℕ) (k : Fin p) :
    flipDiagMatrix p k * flipDiagMatrix p k = 1 := by
  ext i j
  simp only [flipDiagMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; by_cases hik : i = k <;> simp [hik]
  · simp [hij]

/-- Every diagonal sign-flip involution matrix `flipDiagMatrix p k` is invertible. -/
theorem flipDiagMatrix_isUnit (p : ℕ) (k : Fin p) : IsUnit (flipDiagMatrix p k) :=
  ⟨⟨flipDiagMatrix p k, flipDiagMatrix p k, flipDiagMatrix_mul_self p k,
    flipDiagMatrix_mul_self p k⟩, rfl⟩

@[simp, grind =]
theorem flipDiagMatrix_inv (p : ℕ) (k : Fin p) :
    (flipDiagMatrix p k)⁻¹ = flipDiagMatrix p k :=
  inv_eq_right_inv (flipDiagMatrix_mul_self p k)

/-- Conjugation characterization of `t`-axis flip: `kktMatrix (flipCoord pts t) = D_k W D_k`
where `k = Fin.natAdd m t.succ`. -/
theorem kktMatrix_flipCoord_eq_conj {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) :
    let D := flipDiagMatrix (m + (n + 1)) (Fin.natAdd m t.succ)
    kktMatrix (flipCoord pts t) = D * kktMatrix pts * D := by
  dsimp only
  set k := Fin.natAdd m t.succ
  set D := flipDiagMatrix (m + (n + 1)) k
  ext i j
  simp only [D, flipDiagMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun r ↦ ?_) j)
    (fun r ↦ Fin.addCases (fun b ↦ ?_) (fun s ↦ ?_) j) i
  · have hA := congrFun₂ (geomMatrix_flipCoord pts t) a b
    have ha : Fin.castAdd (n + 1) a ≠ k := castAdd_ne_natAdd a t.succ
    have hb : Fin.castAdd (n + 1) b ≠ k := castAdd_ne_natAdd b t.succ
    simp only [kktMatrix_apply_castAdd_castAdd, ha, ↓reduceIte, hb, mul_one, one_mul]
    simpa [geomMatrix_apply] using hA
  · have ha : Fin.castAdd (n + 1) a ≠ k := castAdd_ne_natAdd a t.succ
    refine Fin.cases (by simp [ha, k, Fin.ext_iff]) (fun s ↦ ?_) r
    by_cases hs : s = t
    · subst hs; simp [ha, k, flipVec_self]
    · have hb : Fin.natAdd m s.succ ≠ k := fun h ↦
        hs (Fin.ext (by simpa [k] using congrArg Fin.val h))
      simp [ha, hb, flipVec_ne _ hs]
  · have hb : Fin.castAdd (n + 1) b ≠ k := castAdd_ne_natAdd b t.succ
    refine Fin.cases (by simp [hb, k, Fin.ext_iff]) (fun s ↦ ?_) r
    by_cases hs : s = t
    · subst hs; simp [hb, k, flipVec_self]
    · have ha : Fin.natAdd m s.succ ≠ k := fun h ↦
        hs (Fin.ext (by simpa [k] using congrArg Fin.val h))
      simp [ha, hb, flipVec_ne _ hs]
  · simp

/-- Axis flipping preserves poisedness (invertibility of the KKT matrix). -/
theorem isUnit_kktMatrix_flipCoord_iff {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) :
    IsUnit (kktMatrix (flipCoord pts t)) ↔ IsUnit (kktMatrix pts) := by
  rw [kktMatrix_flipCoord_eq_conj]
  set D := flipDiagMatrix (m + (n + 1)) (Fin.natAdd m t.succ)
  have hD : IsUnit D := flipDiagMatrix_isUnit _ _
  rw [IsUnit.mul_iff, IsUnit.mul_iff]
  exact ⟨fun ⟨⟨_, hW⟩, _⟩ ↦ hW, fun hW ↦ ⟨⟨hD, hW⟩, hD⟩⟩

/-- Exact inverse after a `t`-axis flip:
`(kktMatrix (flipCoord pts t))⁻¹ = D_k (kktMatrix pts)⁻¹ D_k`. -/
theorem kktMatrix_flipCoord_inv_eq {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) :
    let D := flipDiagMatrix (m + (n + 1)) (Fin.natAdd m t.succ)
    (kktMatrix (flipCoord pts t))⁻¹ = D * (kktMatrix pts)⁻¹ * D := by
  dsimp only
  set k := Fin.natAdd m t.succ
  set D := flipDiagMatrix (m + (n + 1)) k
  rw [kktMatrix_flipCoord_eq_conj]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, flipDiagMatrix_inv, Matrix.mul_assoc]

/-- The flip perturbation `kktMatrix (flipCoord pts t) - kktMatrix pts` has rank at most `2`. -/
theorem rank_kktMatrix_flipCoord_sub_le {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) :
    Matrix.rank (kktMatrix (flipCoord pts t) - kktMatrix pts) ≤ 2 := by
  rw [kktMatrix_flipCoord_sub_eq_rank2]
  exact rank_add_vecMulVec_le_two _ _

/-- Exact rank-2 characterization for `t`-axis flipping: the perturbation has rank `2` if and
only if at least one interpolation point has nonzero `t`-th coordinate (otherwise it is `0`). -/
theorem rank_kktMatrix_flipCoord_sub_eq_two_iff {n m : ℕ} (pts : Fin m → Euc n) (t : Fin n) :
    Matrix.rank (kktMatrix (flipCoord pts t) - kktMatrix pts) = 2 ↔ ∃ i : Fin m, pts i t ≠ 0 := by
  rw [kktMatrix_flipCoord_sub_eq_rank2]
  let k : Fin (m + (n + 1)) := Fin.natAdd m t.succ
  let w := flipPerturbVec pts t
  have hwk : w k = 0 := by simp [k, w, flipPerturbVec_natAdd]
  constructor
  · intro hrank
    by_contra hzero
    push Not at hzero
    have hw0 : w = 0 := by
      ext j
      refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) j
      · simp [w, flipPerturbVec_castAdd, hzero i]
      · simp [w, flipPerturbVec_natAdd]
    have h0 :
        Matrix.rank (vecMulVec (Pi.single k (1 : ℝ)) w + vecMulVec w (Pi.single k (1 : ℝ))) =
          0 := by
      simp [hw0]
    rw [h0] at hrank
    exact absurd hrank (by decide)
  · rintro ⟨i, hi⟩
    have hw0 : w ≠ 0 := by
      intro h0
      have hi0 := congr_fun h0 (Fin.castAdd (n + 1) i)
      simp only [w, flipPerturbVec_castAdd, Pi.zero_apply] at hi0
      exact hi (mul_eq_zero.mp hi0 |>.resolve_left (by norm_num))
    exact rank_add_vecMulVec_eq_two_of k hwk hw0

/-- Whenever the initial KKT matrix `kktMatrix pts` is invertible, a `t`-axis flip induces a
strict Rank-2 perturbation `Matrix.rank (kktMatrix (flipCoord pts t) - kktMatrix pts) = 2`. -/
theorem rank_kktMatrix_flipCoord_sub_eq_two_of_isUnit {n m : ℕ} {pts : Fin m → Euc n}
    (hunit : IsUnit (kktMatrix pts)) (t : Fin n) :
    Matrix.rank (kktMatrix (flipCoord pts t) - kktMatrix pts) = 2 :=
  (rank_kktMatrix_flipCoord_sub_eq_two_iff pts t).mpr
    (exists_coord_ne_zero_of_isUnit_kktMatrix hunit t)

/-- Degenerate boundary of Theorem 1: if every interpolation point vanishes on coordinate `t`
(`∀ i, pts i t = 0`), then `flipCoord pts t = pts`, so `ΔW = 0` has rank `0` (not `2`). -/
theorem rank_kktMatrix_flipCoord_sub_eq_zero_of_forall_eq_zero {n m : ℕ} {pts : Fin m → Euc n}
    {t : Fin n} (hzero : ∀ i : Fin m, pts i t = 0) :
    kktMatrix (flipCoord pts t) - kktMatrix pts = 0 ∧
      Matrix.rank (kktMatrix (flipCoord pts t) - kktMatrix pts) = 0 := by
  have hw0 : flipPerturbVec pts t = 0 := by
    ext j
    refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) j
    · simp [flipPerturbVec_castAdd, hzero i]
    · simp [flipPerturbVec_natAdd]
  have hsub : kktMatrix (flipCoord pts t) - kktMatrix pts = 0 := by
    rw [kktMatrix_flipCoord_sub_eq_rank2, hw0]
    simp
  exact ⟨hsub, by rw [hsub, Matrix.rank_zero]⟩

/-- Theorem 1 (`arXiv:2607.22538v1`, Section 3.1, `main.tex:131–135`): under poisedness
`IsUnit (kktMatrix pts)`, updating each point `x_i ↦ x_i + (-2 x_i^{(t)}) e_t` leaves the
geometry sub-matrix `A` identically unchanged and induces a strict Rank-2 KKT perturbation. -/
theorem theorem1_flipCoord_rank2 {n m : ℕ} {pts : Fin m → Euc n}
    (hunit : IsUnit (kktMatrix pts)) (t : Fin n) :
    (∀ i : Fin m,
        flipCoord pts t i = pts i + (-2 * pts i t) • EuclideanSpace.single t (1 : ℝ)) ∧
      geomMatrix (flipCoord pts t) = geomMatrix pts ∧
      Matrix.rank (kktMatrix (flipCoord pts t) - kktMatrix pts) = 2 := by
  refine ⟨fun i ↦ ?_, geomMatrix_flipCoord pts t,
    rank_kktMatrix_flipCoord_sub_eq_two_of_isUnit hunit t⟩
  rw [flipCoord_apply, flipVec_eq_sub_smul, sub_eq_add_neg, ← neg_smul]
  ring_nf

end AxisFlipping

/-! ### Rank-2 Updating Formula, Repairs, and Counterexample -/

section Rank2Update

/-- Rank-2 update scalar `α = e_kᵀ H e_k`. -/
def rank2PowAlpha {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) : ℝ :=
  dotProduct (Pi.single k 1) (H.mulVec (Pi.single k 1))

/-- Definitional unfolding of `rank2PowAlpha`. -/
theorem rank2PowAlpha_def {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) :
    rank2PowAlpha H k = dotProduct (Pi.single k 1) (H.mulVec (Pi.single k 1)) := by rfl

/-- Rank-2 update scalar `β = (e_k - H w)ᵀ w`. -/
def rank2PowBeta {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) (w : Fin p → ℝ) : ℝ :=
  dotProduct (Pi.single k 1 - H.mulVec w) w

/-- Definitional unfolding of `rank2PowBeta`. -/
theorem rank2PowBeta_def {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) (w : Fin p → ℝ) :
    rank2PowBeta H k w = dotProduct (Pi.single k 1 - H.mulVec w) w := by rfl

/-- Rank-2 update scalar `τ = e_kᵀ H w`. -/
def rank2PowTau {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) (w : Fin p → ℝ) : ℝ :=
  dotProduct (Pi.single k 1) (H.mulVec w)

/-- Definitional unfolding of `rank2PowTau`. -/
theorem rank2PowTau_def {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) (w : Fin p → ℝ) :
    rank2PowTau H k w = dotProduct (Pi.single k 1) (H.mulVec w) := by rfl

/-- Rank-2 update denominator `σ = α β + τ²`. -/
def rank2PowSigma {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) (w : Fin p → ℝ) : ℝ :=
  rank2PowAlpha H k * rank2PowBeta H k w + (rank2PowTau H k w) ^ 2

/-- Definitional unfolding of `rank2PowSigma`. -/
theorem rank2PowSigma_def {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) (w : Fin p → ℝ) :
    rank2PowSigma H k w = rank2PowAlpha H k * rank2PowBeta H k w + (rank2PowTau H k w) ^ 2 := by rfl

/-- Powell's column-replacement Rank-2 inverse updating operator, taking `w` to be the new
`k`-th column `W_new *ᵥ e_k`. -/
noncomputable def rank2UpdateCol {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p)
    (w : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let e : Fin p → ℝ := Pi.single k 1
  let He := H.mulVec e
  let emHw := e - H.mulVec w
  let alpha := rank2PowAlpha H k
  let beta := rank2PowBeta H k w
  let tau := rank2PowTau H k w
  let sigma := rank2PowSigma H k w
  H + sigma⁻¹ •
    (alpha • vecMulVec emHw emHw - beta • vecMulVec He He +
      tau • (vecMulVec He emHw + vecMulVec emHw He))

/-- Definitional unfolding of `rank2UpdateCol`. -/
theorem rank2UpdateCol_def {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) (w : Fin p → ℝ) :
    rank2UpdateCol H k w =
      let e : Fin p → ℝ := Pi.single k 1
      let He := H.mulVec e
      let emHw := e - H.mulVec w
      let alpha := rank2PowAlpha H k
      let beta := rank2PowBeta H k w
      let tau := rank2PowTau H k w
      let sigma := rank2PowSigma H k w
      H + sigma⁻¹ •
        (alpha • vecMulVec emHw emHw - beta • vecMulVec He He +
          tau • (vecMulVec He emHw + vecMulVec emHw He)) := by rfl

/-- Symmetric Rank-2 perturbation form `ΔW = e_k uᵀ + u e_kᵀ` written as a 2-column Woodbury
factorization `V * J * Vᵀ` with `V = [e_k, u]` and `J = [[0, 1], [1, 0]]`. -/
private noncomputable def twoColU {p : ℕ} (e u : Fin p → ℝ) : Matrix (Fin p) (Fin 2) ℝ :=
  Matrix.of fun i a ↦ if a = 0 then e i else u i

private def twoColJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

private lemma twoColJ_mul_self : twoColJ * twoColJ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoColJ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma twoColJ_isUnit : IsUnit twoColJ :=
  ⟨⟨twoColJ, twoColJ, twoColJ_mul_self, twoColJ_mul_self⟩, rfl⟩

private lemma twoColJ_inv : twoColJ⁻¹ = twoColJ :=
  inv_eq_right_inv twoColJ_mul_self

private lemma twoCol_woodbury_factor {p : ℕ} (e u : Fin p → ℝ) :
    vecMulVec e u + vecMulVec u e = twoColU e u * twoColJ * (twoColU e u)ᵀ := by
  ext i j
  simp only [Matrix.add_apply, vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
    twoColU, twoColJ, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, add_comm]

private lemma cap_mat_det_and_inv {a b g : ℝ} (hδ : (1 + b) ^ 2 - a * g ≠ 0) :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, 1 + b], ![1 + b, g]]
    C.det = -((1 + b) ^ 2 - a * g) ∧
      IsUnit C ∧
      C⁻¹ = (-((1 + b) ^ 2 - a * g))⁻¹ • Matrix.of ![![g, -(1 + b)], ![-(1 + b), a]] := by
  dsimp only
  set C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, 1 + b], ![1 + b, g]]
  set δ : ℝ := (1 + b) ^ 2 - a * g
  set Cinv : Matrix (Fin 2) (Fin 2) ℝ := (-δ)⁻¹ • Matrix.of ![![g, -(1 + b)], ![-(1 + b), a]]
  have hdet : C.det = -δ := by
    rw [Matrix.det_fin_two]
    simp only [C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, δ]
    ring
  have hmulR : C * Cinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [C, Cinv, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Matrix.one_apply]
    · simp only [↓reduceIte]
      calc a * ((-δ)⁻¹ * g) + (1 + b) * ((-δ)⁻¹ * -(1 + b))
          = (-δ) * (-δ)⁻¹ := by simp only [δ]; ring
        _ = 1 := mul_inv_cancel₀ (neg_ne_zero.mpr hδ)
    · change a * ((-δ)⁻¹ * -(1 + b)) + (1 + b) * ((-δ)⁻¹ * a) = 0; ring
    · change (1 + b) * ((-δ)⁻¹ * g) + g * ((-δ)⁻¹ * -(1 + b)) = 0; ring
    · simp only [↓reduceIte]
      calc (1 + b) * ((-δ)⁻¹ * -(1 + b)) + g * ((-δ)⁻¹ * a)
          = (-δ) * (-δ)⁻¹ := by simp only [δ]; ring
        _ = 1 := mul_inv_cancel₀ (neg_ne_zero.mpr hδ)
  have hmulL : Cinv * C = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [C, Cinv, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Matrix.one_apply]
    · simp only [↓reduceIte]
      calc (-δ)⁻¹ * g * a + (-δ)⁻¹ * -(1 + b) * (1 + b)
          = (-δ) * (-δ)⁻¹ := by simp only [δ]; ring
        _ = 1 := mul_inv_cancel₀ (neg_ne_zero.mpr hδ)
    · change (-δ)⁻¹ * g * (1 + b) + (-δ)⁻¹ * -(1 + b) * g = 0; ring
    · change (-δ)⁻¹ * -(1 + b) * a + (-δ)⁻¹ * a * (1 + b) = 0; ring
    · simp only [↓reduceIte]
      calc (-δ)⁻¹ * -(1 + b) * (1 + b) + (-δ)⁻¹ * a * g
          = (-δ) * (-δ)⁻¹ := by simp only [δ]; ring
        _ = 1 := mul_inv_cancel₀ (neg_ne_zero.mpr hδ)
  exact ⟨hdet, ⟨⟨C, Cinv, hmulR, hmulL⟩, rfl⟩, inv_eq_right_inv hmulR⟩

/-- Denominator `δ = (1 + e_kᵀ H u)² - (e_kᵀ H e_k)(uᵀ H u)` for the 2-column perturbation SMW
update when `ΔW = e_k uᵀ + u e_kᵀ`. -/
def rank2PerturbDelta {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) (u : Fin p → ℝ) : ℝ :=
  (1 + dotProduct (Pi.single k 1) (H.mulVec u)) ^ 2 -
    dotProduct (Pi.single k 1) (H.mulVec (Pi.single k 1)) * dotProduct u (H.mulVec u)

/-- Definitional unfolding of `rank2PerturbDelta`. -/
theorem rank2PerturbDelta_def {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) (u : Fin p → ℝ) :
    rank2PerturbDelta H k u =
      (1 + dotProduct (Pi.single k 1) (H.mulVec u)) ^ 2 -
        dotProduct (Pi.single k 1) (H.mulVec (Pi.single k 1)) * dotProduct u (H.mulVec u) := by rfl

/-- Exact 2×2 Sherman–Morrison–Woodbury update for a symmetric perturbation
`ΔW = e_k uᵀ + u e_kᵀ` using `u` directly (`rank2PerturbDelta H k u`). -/
noncomputable def rank2UpdatePerturb {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p)
    (u : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let e : Fin p → ℝ := Pi.single k 1
  let He := H.mulVec e
  let Hu := H.mulVec u
  let a := dotProduct e He
  let b := dotProduct e Hu
  let g := dotProduct u Hu
  let delta := rank2PerturbDelta H k u
  H - delta⁻¹ •
    ((-g) • vecMulVec He He + (-a) • vecMulVec Hu Hu +
      (1 + b) • (vecMulVec He Hu + vecMulVec Hu He))

/-- Definitional unfolding of `rank2UpdatePerturb`. -/
theorem rank2UpdatePerturb_def {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) (u : Fin p → ℝ) :
    rank2UpdatePerturb H k u =
      let e : Fin p → ℝ := Pi.single k 1
      let He := H.mulVec e
      let Hu := H.mulVec u
      let a := dotProduct e He
      let b := dotProduct e Hu
      let g := dotProduct u Hu
      let delta := rank2PerturbDelta H k u
      H - delta⁻¹ •
        ((-g) • vecMulVec He He + (-a) • vecMulVec Hu Hu +
          (1 + b) • (vecMulVec He Hu + vecMulVec Hu He)) := by rfl

private lemma transpose_twoColU_mul_mul_twoColU {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hHs : H.IsSymm) (e u : Fin p → ℝ) :
    let V := twoColU e u
    twoColJ⁻¹ + Vᵀ * H * V =
      Matrix.of ![![dotProduct e (H.mulVec e), 1 + dotProduct e (H.mulVec u)],
        ![1 + dotProduct e (H.mulVec u), dotProduct u (H.mulVec u)]] := by
  dsimp only
  rw [twoColJ_inv]
  have hcomm : dotProduct u (H.mulVec e) = dotProduct e (H.mulVec u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHs.eq, dotProduct_comm,
      Matrix.dotProduct_mulVec]
  ext a b
  fin_cases a <;> fin_cases b
  · simp only [twoColJ, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    change (0 : ℝ) + ∑ x_1 : Fin p, (∑ x : Fin p, e x * H x x_1) * e x_1 =
      dotProduct e (H.mulVec e)
    rw [zero_add]
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  · simp only [twoColJ, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    change (1 : ℝ) + ∑ x_1 : Fin p, (∑ x : Fin p, e x * H x x_1) * u x_1 =
      1 + dotProduct e (H.mulVec u)
    rw [← hcomm]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [hHs.apply]; ring
  · simp only [twoColJ, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    change (1 : ℝ) + ∑ x_1 : Fin p, (∑ x : Fin p, u x * H x x_1) * e x_1 =
      1 + dotProduct e (H.mulVec u)
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [hHs.apply]; ring
  · simp only [twoColJ, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply]
    change (0 : ℝ) + ∑ x_1 : Fin p, (∑ x : Fin p, u x * H x x_1) * u x_1 =
      dotProduct u (H.mulVec u)
    rw [zero_add]
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Exactness and invertibility criterion for the perturbation-vector 2×2 SMW update
`W + e_k uᵀ + u e_kᵀ`: when `W` is symmetric and invertible (`H = W⁻¹`), `W + e_k uᵀ + u e_kᵀ`
is invertible if and only if `rank2PerturbDelta H k u ≠ 0`, and its inverse equals
`rank2UpdatePerturb H k u`. -/
theorem rank2UpdatePerturb_eq_inv {p : ℕ} {W : Matrix (Fin p) (Fin p) ℝ} (hWs : W.IsSymm)
    (hWu : IsUnit W) (k : Fin p) (u : Fin p → ℝ) :
    let H := W⁻¹
    let e : Fin p → ℝ := Pi.single k 1
    (IsUnit (W + vecMulVec e u + vecMulVec u e) ↔ rank2PerturbDelta H k u ≠ 0) ∧
      (rank2PerturbDelta H k u ≠ 0 →
        (W + vecMulVec e u + vecMulVec u e)⁻¹ = rank2UpdatePerturb H k u) := by
  dsimp only
  set H := W⁻¹
  set e : Fin p → ℝ := Pi.single k 1
  have hHs : H.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hWs.eq]
  set V := twoColU e u
  have hfac : W + vecMulVec e u + vecMulVec u e = W + V * twoColJ * Vᵀ := by
    rw [add_assoc, twoCol_woodbury_factor e u]
  have hCeq := transpose_twoColU_mul_mul_twoColU hHs e u
  have hdetC : (twoColJ⁻¹ + Vᵀ * H * V).det = -rank2PerturbDelta H k u := by
    rw [hCeq, Matrix.det_fin_two]
    simp only [rank2PerturbDelta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hiff : IsUnit (W + vecMulVec e u + vecMulVec u e) ↔ rank2PerturbDelta H k u ≠ 0 := by
    rw [hfac, Matrix.isUnit_add_mul_mul_iff V Vᵀ hWu twoColJ_isUnit,
      Matrix.isUnit_iff_isUnit_det, hdetC, isUnit_iff_ne_zero, neg_ne_zero]
  refine ⟨hiff, fun hδ ↦ ?_⟩
  rw [hfac]
  have hCu : IsUnit (twoColJ⁻¹ + Vᵀ * H * V) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [hdetC]; exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hδ))
  rw [Matrix.add_mul_mul_inv_eq_sub W V twoColJ Vᵀ hWu twoColJ_isUnit hCu]
  have ⟨_, _, hCinv⟩ := cap_mat_det_and_inv hδ
  change H - H * V * (twoColJ⁻¹ + Vᵀ * H * V)⁻¹ * Vᵀ * H = rank2UpdatePerturb H k u
  rw [hCeq, hCinv]
  set δ := rank2PerturbDelta H k u
  set a := dotProduct e (H.mulVec e)
  set b := dotProduct e (H.mulVec u)
  set g := dotProduct u (H.mulVec u)
  ext i j
  have hHi_e : (H * V) i 0 = H.mulVec e i := by
    simp [Matrix.mul_apply, V, twoColU, Matrix.mulVec, dotProduct]
  have hHi_u : (H * V) i 1 = H.mulVec u i := by
    simp [Matrix.mul_apply, V, twoColU, Matrix.mulVec, dotProduct]
  have hVj_e : (Vᵀ * H) 0 j = H.mulVec e j := by
    have hej : dotProduct e (fun r ↦ H r j) = H.mulVec e j := by
      simp [dotProduct, Matrix.mulVec, hHs.apply, mul_comm]
    simpa [Matrix.mul_apply, V, twoColU, dotProduct] using hej
  have hVj_u : (Vᵀ * H) 1 j = H.mulVec u j := by
    have huj : dotProduct u (fun r ↦ H r j) = H.mulVec u j := by
      simp [dotProduct, Matrix.mulVec, hHs.apply, mul_comm]
    simpa [Matrix.mul_apply, V, twoColU, dotProduct] using huj
  have hLHS :
      (H * V * ((-δ)⁻¹ • Matrix.of ![![g, -(1 + b)], ![-(1 + b), a]]) * Vᵀ * H) i j =
        δ⁻¹ * ((-g) * (H.mulVec e i * H.mulVec e j) + (-a) * (H.mulVec u i * H.mulVec u j) +
          (1 + b) * (H.mulVec e i * H.mulVec u j + H.mulVec u i * H.mulVec e j)) := by
    have hsplit :
        H * V * ((-δ)⁻¹ • Matrix.of ![![g, -(1 + b)], ![-(1 + b), a]]) * Vᵀ * H =
          ((-δ)⁻¹) • ((H * V) * Matrix.of ![![g, -(1 + b)], ![-(1 + b), a]] * (Vᵀ * H)) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    change (H * V * ((-δ)⁻¹ • Matrix.of ![![g, -(1 + b)], ![-(1 + b), a]]) * Vᵀ * H) i j = _
    rw [hsplit, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hVj_e, hVj_u,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, inv_neg]
    change -δ⁻¹ * (((H * V) i 0 * g + (H * V) i 1 * -(1 + b)) * H.mulVec e j +
        ((H * V) i 0 * -(1 + b) + (H * V) i 1 * a) * H.mulVec u j) = _
    rw [hHi_e, hHi_u]
    ring
  rw [Matrix.sub_apply]
  change H i j - (H * V * ((-δ)⁻¹ • Matrix.of ![![g, -(1 + b)], ![-(1 + b), a]]) * Vᵀ * H) i j =
    rank2UpdatePerturb H k u i j
  rw [hLHS]
  simp only [rank2UpdatePerturb_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  change H i j -
      δ⁻¹ * ((-g) * (H.mulVec e i * H.mulVec e j) + (-a) * (H.mulVec u i * H.mulVec u j) +
        (1 + b) * (H.mulVec e i * H.mulVec u j + H.mulVec u i * H.mulVec e j)) =
    H i j - δ⁻¹ *
      ((-g) * (H.mulVec e i * H.mulVec e j) + (-a) * (H.mulVec u i * H.mulVec u j) +
        (1 + b) * (H.mulVec e i * H.mulVec u j + H.mulVec u i * H.mulVec e j))
  rfl

/-- Column-replacement Rank-2 updating theorem (Powell's formula): whenever `W` and `W_new` are
symmetric matrices agreeing outside row and column `k`, and `W` is invertible with `H = W⁻¹`
and `w = W_new *ᵥ e_k` (the `k`-th column of `W_new`):
1. `rank2PowSigma H k w = rank2PerturbDelta H k u` where `ΔW = e_k uᵀ + u e_kᵀ`,
2. `W_new.det = rank2PowSigma H k w * W.det`,
3. `IsUnit W_new ↔ rank2PowSigma H k w ≠ 0`, and
4. when `rank2PowSigma H k w ≠ 0` (equivalently `IsUnit W_new`), `W_new⁻¹ = rank2UpdateCol H k w`.
-/
theorem rank2UpdateCol_eq_inv_of_sigma_ne_zero {p : ℕ} {W W_new : Matrix (Fin p) (Fin p) ℝ}
    (hWs : W.IsSymm) (hWns : W_new.IsSymm) (hWu : IsUnit W) (k : Fin p)
    (hoff : ∀ i j : Fin p, i ≠ k → j ≠ k → W_new i j = W i j) :
    let H := W⁻¹
    let w := W_new.mulVec (Pi.single k 1)
    let u : Fin p → ℝ := fun j ↦
      let diff := W_new j k - W j k
      if j = k then (1 / 2 : ℝ) * diff else diff
    (rank2PowSigma H k w = rank2PerturbDelta H k u) ∧
      (W_new.det = rank2PowSigma H k w * W.det) ∧
      (IsUnit W_new ↔ rank2PowSigma H k w ≠ 0) ∧
      (rank2PowSigma H k w ≠ 0 → W_new⁻¹ = rank2UpdateCol H k w) := by
  dsimp only
  set H := W⁻¹
  set e : Fin p → ℝ := Pi.single k 1
  set w := W_new.mulVec e
  set u : Fin p → ℝ := fun j ↦
    let diff := W_new j k - W j k
    if j = k then (1 / 2 : ℝ) * diff else diff
  have hHs : H.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hWs.eq]
  have hW_decomp : W_new = W + vecMulVec e u + vecMulVec u e := by
    rw [add_assoc, add_vecMulVec_basis_eq_of]
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · subst hik; subst hjk; simp [u]; ring
    · subst hik; rw [hWns.apply, hWs.apply]; simp [u, hjk]
    · subst hjk; simp [u, hik]
    · simp [hik, hjk, hoff i j hik hjk]
  let c : ℝ := u k
  have hw_eq : w = W.mulVec e + u + c • e := by
    ext j
    have hwe : w j = W_new j k := by simp [w, e]
    have hWe : W.mulVec e j = W j k := by simp [e]
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwe, hWe]
    by_cases hjk : j = k
    · subst hjk; simp [u, c, e]; ring
    · simp [u, e, hjk]
  have hHW : H * W = 1 := nonsing_inv_mul W ((isUnit_iff_isUnit_det W).mp hWu)
  have hHWe : H.mulVec (W.mulVec e) = e := by
    rw [Matrix.mulVec_mulVec, hHW, Matrix.one_mulVec]
  have hHw : H.mulVec w = e + H.mulVec u + c • H.mulVec e := by
    rw [hw_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hHWe]
  have hemHw : e - H.mulVec w = -(H.mulVec u) - c • (H.mulVec e) := by
    ext i; simp [hHw]; ring
  set a := dotProduct e (H.mulVec e)
  set b := dotProduct e (H.mulVec u)
  set g := dotProduct u (H.mulVec u)
  have ha_eq : rank2PowAlpha H k = a := rfl
  have htau_eq : rank2PowTau H k w = 1 + b + a * c := by
    simp only [rank2PowTau, hHw, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hee : dotProduct e e = 1 := by simp [e, dotProduct_single]
    rw [hee]; simp only [a, b]; ring
  have hc_dot : dotProduct u e = c := by simp [e, dotProduct_single, c]
  have hHu_We : dotProduct (H.mulVec u) (W.mulVec e) = c := by
    have h1 : dotProduct (H.mulVec u) (W.mulVec e) = dotProduct u e := by
      calc dotProduct (H.mulVec u) (W.mulVec e)
          = dotProduct (Wᵀ.mulVec (H.mulVec u)) e := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = dotProduct (W.mulVec (H.mulVec u)) e := by rw [hWs.eq]
        _ = dotProduct ((W * H).mulVec u) e := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct u e := by
            rw [mul_nonsing_inv W ((isUnit_iff_isUnit_det W).mp hWu), Matrix.one_mulVec]
    rw [h1, hc_dot]
  have hHe_We : dotProduct (H.mulVec e) (W.mulVec e) = 1 := by
    have h1 : dotProduct (H.mulVec e) (W.mulVec e) = dotProduct e e := by
      calc dotProduct (H.mulVec e) (W.mulVec e)
          = dotProduct (Wᵀ.mulVec (H.mulVec e)) e := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = dotProduct (W.mulVec (H.mulVec e)) e := by rw [hWs.eq]
        _ = dotProduct ((W * H).mulVec e) e := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct e e := by
            rw [mul_nonsing_inv W ((isUnit_iff_isUnit_det W).mp hWu), Matrix.one_mulVec]
    simpa [e, dotProduct_single] using h1
  have hHu_e : dotProduct (H.mulVec u) e = b := by
    rw [dotProduct_comm]
  have hHu_u : dotProduct (H.mulVec u) u = g := by
    rw [dotProduct_comm]
  have hHe_u : dotProduct (H.mulVec e) u = b := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHs.eq,
      dotProduct_comm]
  have hHe_e : dotProduct (H.mulVec e) e = a := by
    rw [dotProduct_comm]
  have hbeta_eq : rank2PowBeta H k w = -2 * c - 2 * b * c - g - a * c ^ 2 := by
    rw [rank2PowBeta, hemHw, hw_eq]
    simp only [sub_eq_add_neg, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      neg_dotProduct, smul_eq_mul]
    rw [hHu_We, hHu_u, hHu_e, hHe_We, hHe_u, hHe_e]
    ring
  have hsigma : rank2PowSigma H k w = rank2PerturbDelta H k u := by
    simp only [rank2PowSigma, ha_eq, hbeta_eq, htau_eq, rank2PerturbDelta, a, b, g, e]
    ring
  have hpert := rank2UpdatePerturb_eq_inv hWs hWu k u
  have hpert' :
      (IsUnit W_new ↔ rank2PerturbDelta H k u ≠ 0) ∧
        (rank2PerturbDelta H k u ≠ 0 → W_new⁻¹ = rank2UpdatePerturb H k u) := by
    simpa [← hW_decomp, H, e] using hpert
  have hdet : W_new.det = rank2PowSigma H k w * W.det := by
    rw [hsigma, hW_decomp, add_assoc, twoCol_woodbury_factor e u,
      Matrix.det_add_mul_mul_eq_mul_det (twoColU e u) (twoColU e u)ᵀ hWu twoColJ_isUnit]
    have hJdet : twoColJ.det = -1 := by
      rw [twoColJ, Matrix.det_fin_two]; simp
    have hCeq : (twoColJ⁻¹ + (twoColU e u)ᵀ * H * twoColU e u).det = -rank2PerturbDelta H k u := by
      rw [transpose_twoColU_mul_mul_twoColU hHs e u, Matrix.det_fin_two]
      simp only [rank2PerturbDelta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, e]
      ring
    rw [hJdet, hCeq]; ring
  refine ⟨hsigma, hdet, by simpa [hsigma] using hpert'.1, fun hσ ↦ ?_⟩
  have hδ : rank2PerturbDelta H k u ≠ 0 := hsigma ▸ hσ
  rw [hpert'.2 hδ, rank2UpdatePerturb_def, ← hsigma]
  change H - (rank2PowSigma H k w)⁻¹ •
      ((-g) • vecMulVec (H.mulVec e) (H.mulVec e) + (-a) • vecMulVec (H.mulVec u) (H.mulVec u) +
        (1 + b) • (vecMulVec (H.mulVec e) (H.mulVec u) + vecMulVec (H.mulVec u) (H.mulVec e))) =
    rank2UpdateCol H k w
  rw [rank2UpdateCol_def, sub_eq_add_neg]
  congr 1
  rw [← neg_smul,
    show -(rank2PowSigma H k w)⁻¹ = (rank2PowSigma H k w)⁻¹ * (-1) by ring,
    mul_smul, neg_one_smul]
  congr 1
  change -((-g) • vecMulVec (H.mulVec e) (H.mulVec e) + (-a) • vecMulVec (H.mulVec u) (H.mulVec u) +
        (1 + b) • (vecMulVec (H.mulVec e) (H.mulVec u) + vecMulVec (H.mulVec u) (H.mulVec e))) =
    rank2PowAlpha H k • vecMulVec (e - H.mulVec w) (e - H.mulVec w) -
      rank2PowBeta H k w • vecMulVec (H.mulVec e) (H.mulVec e) +
      rank2PowTau H k w •
        (vecMulVec (H.mulVec e) (e - H.mulVec w) + vecMulVec (e - H.mulVec w) (H.mulVec e))
  rw [ha_eq, hbeta_eq, htau_eq, hemHw]
  ext i j
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    vecMulVec_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Same theorem as `rank2UpdateCol_eq_inv_of_sigma_ne_zero` parameterized by `IsUnit W_new`. -/
theorem rank2UpdateCol_eq_inv_of_isUnit {p : ℕ} {W W_new : Matrix (Fin p) (Fin p) ℝ}
    (hWs : W.IsSymm) (hWns : W_new.IsSymm) (hWu : IsUnit W) (hWnu : IsUnit W_new) (k : Fin p)
    (hoff : ∀ i j : Fin p, i ≠ k → j ≠ k → W_new i j = W i j) :
    let H := W⁻¹
    let w := W_new.mulVec (Pi.single k 1)
    rank2PowSigma H k w ≠ 0 ∧ W_new⁻¹ = rank2UpdateCol H k w := by
  have h := rank2UpdateCol_eq_inv_of_sigma_ne_zero hWs hWns hWu k hoff
  have hσ : rank2PowSigma W⁻¹ k (W_new.mulVec (Pi.single k 1)) ≠ 0 := h.2.2.1.mp hWnu
  exact ⟨hσ, h.2.2.2 hσ⟩

/-- On a `t`-axis flip (`W_new = kktMatrix (flipCoord pts t)`), the column-replacement denominator
satisfies `rank2PowSigma H k w = 1` and `rank2UpdateCol H k w` recovers `D_k H D_k = W_new⁻¹`. -/
theorem rank2UpdateCol_flipCoord_eq {n m : ℕ} {pts : Fin m → Euc n}
    (hunit : IsUnit (kktMatrix pts)) (t : Fin n) :
    let W := kktMatrix pts
    let W_new := kktMatrix (flipCoord pts t)
    let k : Fin (m + (n + 1)) := Fin.natAdd m t.succ
    let w := W_new.mulVec (Pi.single k 1)
    rank2PowSigma W⁻¹ k w = 1 ∧
      rank2UpdateCol W⁻¹ k w = W_new⁻¹ ∧
      rank2UpdateCol W⁻¹ k w =
        flipDiagMatrix (m + (n + 1)) k * W⁻¹ * flipDiagMatrix (m + (n + 1)) k := by
  dsimp only
  set W := kktMatrix pts
  set W_new := kktMatrix (flipCoord pts t)
  set k : Fin (m + (n + 1)) := Fin.natAdd m t.succ
  set w := W_new.mulVec (Pi.single k 1)
  have hoff : ∀ i j, i ≠ k → j ≠ k → W_new i j = W i j := by
    intro i j hi hj
    have hsub := congrFun₂ (kktMatrix_flipCoord_sub_eq_rank2 pts t) i j
    rw [Matrix.sub_apply, add_vecMulVec_basis_eq_of, Matrix.of_apply] at hsub
    have hzero : (if i = Fin.natAdd m t.succ then flipPerturbVec pts t j else 0) +
        (if j = Fin.natAdd m t.succ then flipPerturbVec pts t i else 0) = 0 := by
      simp [k, hi, hj]
    exact sub_eq_zero.mp (hsub.trans hzero)
  have hcol := rank2UpdateCol_eq_inv_of_sigma_ne_zero (kktMatrix_isSymm pts)
    (kktMatrix_isSymm (flipCoord pts t)) hunit k hoff
  have hdet_eq : W_new.det = W.det := by
    rw [show W_new = flipDiagMatrix (m + (n + 1)) k * W * flipDiagMatrix (m + (n + 1)) k from
      kktMatrix_flipCoord_eq_conj pts t]
    have hDdet : (flipDiagMatrix (m + (n + 1)) k).det = -1 := by
      simp [flipDiagMatrix_def, det_diagonal]
    simp only [det_mul, hDdet]; ring
  have hWdet_ne : W.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det W).mp hunit)
  have hσ1 : rank2PowSigma W⁻¹ k w = 1 := by
    have h2 := hcol.2.1
    rw [hdet_eq] at h2
    exact mul_left_cancel₀ hWdet_ne (by linarith)
  have hinv : rank2UpdateCol W⁻¹ k w = W_new⁻¹ :=
    (hcol.2.2.2 (by rw [hσ1]; exact one_ne_zero)).symm
  refine ⟨hσ1, hinv, ?_⟩
  rw [hinv]
  exact kktMatrix_flipCoord_inv_eq pts t

/-- Counterexample distinguishing the perturbation vector `w_Δ` from Powell's updated-column
vector `w_col`: on the poised `n = 2, m = 4` set `poisedPts4` with axis `t = 0` (`k = 5`),
plugging `w_Δ = flipPerturbVec poisedPts4 0` into `rank2UpdateCol` yields `σ = 4 ≠ 0` yet
produces `-1 / 8` instead of `-1 / 2` at entry `(5, 5)`, failing to invert
`kktMatrix (flipCoord poisedPts4 0)`, whereas both `rank2UpdateCol` on `w_col` and
`rank2UpdatePerturb` on `w_Δ` recover the exact inverse. -/
theorem rank2UpdateCol_eq_pertVec_mismatch_counterexample :
    let pts := poisedPts4
    let W := kktMatrix pts
    let W_new := kktMatrix (flipCoord pts 0)
    let k : Fin 7 := Fin.natAdd 4 (1 : Fin 3)
    let w_Δ := flipPerturbVec pts 0
    let w_col := W_new.mulVec (Pi.single k 1)
    IsUnit W ∧
      IsUnit W_new ∧
      rank2PowSigma W⁻¹ k w_Δ = 4 ∧
      rank2PowSigma W⁻¹ k w_Δ ≠ 0 ∧
      rank2UpdateCol W⁻¹ k w_Δ ≠ W_new⁻¹ ∧
      W_new * rank2UpdateCol W⁻¹ k w_Δ ≠ 1 ∧
      rank2UpdateCol W⁻¹ k w_col = W_new⁻¹ ∧
      rank2UpdatePerturb W⁻¹ k w_Δ = W_new⁻¹ := by
  dsimp only
  set pts := poisedPts4
  set W := kktMatrix pts
  set W_new := kktMatrix (flipCoord pts 0)
  set k : Fin 7 := Fin.natAdd 4 (1 : Fin 3)
  set w_Δ := flipPerturbVec pts 0
  set w_col := W_new.mulVec (Pi.single k 1)
  have hk5 : k = (5 : Fin 7) := by decide
  have hWu : IsUnit W := isUnit_kktMatrix_poisedPts4
  have hWnu : IsUnit W_new := (isUnit_kktMatrix_flipCoord_iff pts 0).mpr hWu
  let H0 : Matrix (Fin 7) (Fin 7) ℝ :=
    Matrix.of ![
      ![2 / 3, -1 / 3, -2 / 3, 1 / 3, 1, -1, -4 / 3],
      ![-1 / 3, 1 / 6, 1 / 3, -1 / 6, 0, 1, 1 / 6],
      ![-2 / 3, 1 / 3, 2 / 3, -1 / 3, 0, 0, 4 / 3],
      ![1 / 3, -1 / 6, -1 / 3, 1 / 6, 0, 0, -1 / 6],
      ![1, 0, 0, 0, 0, 0, 0],
      ![-1, 1, 0, 0, 0, -1 / 2, 0],
      ![-4 / 3, 1 / 6, 4 / 3, -1 / 6, 0, 0, -1 / 3]
    ]
  have hW_eq : W =
      Matrix.of ![
        ![0, 0, 0, 0, 1, 0, 0],
        ![0, 1 / 2, 0, 1 / 2, 1, 1, 0],
        ![0, 0, 1 / 2, 2, 1, 0, 1],
        ![0, 1 / 2, 2, 25 / 2, 1, 1, 2],
        ![1, 1, 1, 1, 0, 0, 0],
        ![0, 1, 0, 1, 0, 0, 0],
        ![0, 0, 1, 2, 0, 0, 0]
      ] := by
    ext i j
    refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun r ↦ ?_) j)
      (fun r ↦ Fin.addCases (fun b ↦ ?_) (fun s ↦ ?_) j) i
    · change kktMatrix pts (Fin.castAdd 3 a) (Fin.castAdd 3 b) = _
      rw [kktMatrix_apply_castAdd_castAdd, geomMatrix_apply, PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp [pts] <;> norm_num
    · change kktMatrix pts (Fin.castAdd 3 a) (Fin.natAdd 4 r) = _
      rw [kktMatrix_apply_castAdd_natAdd]
      refine Fin.cases ?_ (fun t ↦ ?_) r
      · rw [coordMatrix_apply_zero]; fin_cases a <;> simp
      · rw [coordMatrix_apply_succ]; fin_cases a <;> fin_cases t <;> simp [pts]
    · change kktMatrix pts (Fin.natAdd 4 r) (Fin.castAdd 3 b) = _
      rw [kktMatrix_apply_natAdd_castAdd]
      refine Fin.cases ?_ (fun t ↦ ?_) r
      · rw [coordMatrix_apply_zero]; fin_cases b <;> simp
      · rw [coordMatrix_apply_succ]; fin_cases t <;> fin_cases b <;> simp [pts]
    · change kktMatrix pts (Fin.natAdd 4 r) (Fin.natAdd 4 s) = _
      rw [kktMatrix_apply_natAdd_natAdd]
      fin_cases r <;> fin_cases s <;> simp
  have hW_inv : W⁻¹ = H0 := by
    apply inv_eq_right_inv
    rw [hW_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, H0] <;> norm_num
  have hWnew_inv : W_new⁻¹ = flipDiagMatrix 7 5 * H0 * flipDiagMatrix 7 5 := by
    have hinv0 := kktMatrix_flipCoord_inv_eq pts 0
    have hD5 : flipDiagMatrix (4 + (2 + 1)) (Fin.natAdd 4 (Fin.succ 0)) = flipDiagMatrix 7 5 := by
      congr 1
    rw [hW_inv] at hinv0
    simpa only [hD5] using hinv0
  have hwΔ_eq : w_Δ = ![0, -2, 0, -2, 0, 0, 0] := by
    ext j
    refine Fin.addCases (fun a ↦ ?_) (fun r ↦ ?_) j
    · dsimp only [w_Δ]; rw [flipPerturbVec_castAdd]; fin_cases a <;> simp [pts]
    · dsimp only [w_Δ]; rw [flipPerturbVec_natAdd]; fin_cases r <;> simp
  have hσ_Δ : rank2PowSigma W⁻¹ k w_Δ = 4 := by
    rw [hW_inv, hwΔ_eq, hk5]
    simp only [rank2PowSigma, rank2PowAlpha, rank2PowBeta, rank2PowTau, dotProduct, Matrix.mulVec,
      Fin.sum_univ_succ, H0, Pi.single_apply]
    norm_num
  have hbad55 : (rank2UpdateCol W⁻¹ k w_Δ) 5 5 ≠ W_new⁻¹ 5 5 := by
    have h1 : (rank2UpdateCol W⁻¹ k w_Δ) 5 5 = -(1 / 8 : ℝ) := by
      rw [rank2UpdateCol_def, hσ_Δ, hW_inv, hwΔ_eq, hk5]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        vecMulVec_apply, Pi.sub_apply, Pi.single_apply, Matrix.mulVec, dotProduct,
        rank2PowAlpha, rank2PowBeta, rank2PowTau, Fin.sum_univ_succ, H0]
      norm_num
    have h2 : W_new⁻¹ 5 5 = -(1 / 2 : ℝ) := by
      rw [hWnew_inv]
      simp only [Matrix.mul_apply, flipDiagMatrix_def, Matrix.diagonal_apply,
        Fin.sum_univ_succ, H0]
      norm_num
    rw [h1, h2]; norm_num
  have hbad_ne : rank2UpdateCol W⁻¹ k w_Δ ≠ W_new⁻¹ := fun h ↦
    hbad55 (congrFun₂ h 5 5)
  have hnot_rinv : W_new * rank2UpdateCol W⁻¹ k w_Δ ≠ 1 := by
    intro hmul
    exact hbad_ne (inv_eq_right_inv hmul).symm
  have hcol := (rank2UpdateCol_flipCoord_eq hWu 0).2.1
  have hpert_inv : rank2UpdatePerturb W⁻¹ k w_Δ = W_new⁻¹ := by
    have hsub : W_new - W = vecMulVec (Pi.single k 1) w_Δ + vecMulVec w_Δ (Pi.single k 1) :=
      kktMatrix_flipCoord_sub_eq_rank2 pts 0
    have hWeq : W + vecMulVec (Pi.single k 1) w_Δ + vecMulVec w_Δ (Pi.single k 1) = W_new := by
      rw [add_assoc, ← hsub]
      abel
    have hres := rank2UpdatePerturb_eq_inv (kktMatrix_isSymm pts) hWu k w_Δ
    have hres' :
        (IsUnit W_new ↔ rank2PerturbDelta W⁻¹ k w_Δ ≠ 0) ∧
          (rank2PerturbDelta W⁻¹ k w_Δ ≠ 0 → W_new⁻¹ = rank2UpdatePerturb W⁻¹ k w_Δ) := by
      simpa [hWeq, W, w_Δ] using hres
    exact (hres'.2 (hres'.1.mp hWnu)).symm
  refine ⟨hWu, hWnu, hσ_Δ, by rw [hσ_Δ]; norm_num, hbad_ne, hnot_rinv, hcol, hpert_inv⟩

end Rank2Update

end Papers.arxiv_2607_22538
