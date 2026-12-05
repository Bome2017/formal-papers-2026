module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Eun-Young Lee, "A
   Grassmann formula for the spectral order of matrices", arXiv:2609.39659,
   https://arxiv.org/abs/2609.39659. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BlockMajorization
public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2609_39659.TraceEqualities

import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Schatten $p$-Norms and the Spectral Order (Section 3, Part I)

This module formalizes the first part of Section 3 ("Schatten $p$-norms and spectral order") of
Mohamed Amine Aouichaoui and Eun-Young Lee, *"A Grassmann formula for the spectral order of
matrices"* (`arXiv:2609.39659`):

1. **Block-diagonal pinching and equality characterization (lines 313–325)**:
   - `blockPinch`, `blockPinch_def`: block-diagonal pinching $\mathcal{E}_m(H)$ of a
     block-partitioned matrix $H \in \mathbb{M}_{n \times \iota}(\mathbb{K})$.
   - `pinchSignUnitary`, `pinchSignUnitary_def`, `blockPinch_eq_sum_pinchSignUnitary`: classical
     pinching representation of $\mathcal{E}_m(H)$ as an average of unitary conjugates of $H$,
     one of which is $H$ itself.
   - `schattenNorm_blockPinch_le`: pinching Schatten $p$-norm inequality
     $\|\mathcal{E}_m(H)\|_p \le \|H\|_p$ for $1 \le p < \infty$.
   - `schattenNorm_blockPinch_eq_iff`: for $1 < p < \infty$ and every matrix
     $H \in \mathbb{M}_{n \times \iota}(\mathbb{K})$,
     $\|\mathcal{E}_m(H)\|_p = \|H\|_p \iff H = \mathcal{E}_m(H)$.
2. **Row square-root matrix $T$, Gram matrix $H = T^* T$, and norm chain `(3.1)`
   (`\label{eq:norm-chain}`, lines 340–367)**:
   - `rowSqrtMatrix`, `gramSqrtMatrix`, `rowSqrtMatrix_mul_conjTranspose` ($T T^* = S$),
     `blockPinch_gramSqrtMatrix` ($\mathcal{E}_m(H) = L$),
     `schattenNorm_gramSqrtMatrix_eq_schattenNorm_sum` ($\|H\|_p = \|S\|_p$).
   - `schattenNorm_rpow_familyJoinSeq_add_sum_familyMeetSeq`:
     $\|L\|_p^p = \|C_m\|_p^p + \sum_{j=2}^m \|D_j\|_p^p$.
   - `schattenNorm_chain_familyJoinSeq`:
     $\|C_m\|_p \le \|L\|_p = \|\mathcal{E}_m(H)\|_p \le \|H\|_p = \|S\|_p$.
3. **Theorem 3.1 (`\label{thm:schatten}`, lines 327–377)**:
   For $A_0, \dots, A_m \in \mathbb{M}_n^+$, $C_m = \bigvee_{j=0}^m A_j$,
   $S = \sum_{j=0}^m A_j$, and $1 < p < \infty$,
   $$\|C_m\|_p = \|S\|_p \iff (\forall i \ne j,\, A_i A_j = 0) \iff C_m = S.$$
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39659

open Filter Matrix Set Submodule Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator MatrixOrder NNReal

variable {n ι : Type*} {𝕜 : Type*} [RCLike 𝕜]

/-! ### 1. Block-Diagonal Pinching and Strict-Convexity Equality Characterization -/

section BlockPinching

variable [DecidableEq ι]

/-- The block-diagonal pinching $\mathcal{E}(H)$ of a matrix
$H \in \mathbb{M}_{n \times \iota}(\mathbb{K})$ partitioned into square diagonal blocks indexed by
$\iota$ (Section 3, lines 313–314). -/
def blockPinch (H : Matrix (n × ι) (n × ι) 𝕜) : Matrix (n × ι) (n × ι) 𝕜 :=
  Matrix.of fun (i, k) (j, l) ↦ if k = l then H (i, k) (j, l) else 0

/-- Definitional expansion of `blockPinch`. -/
theorem blockPinch_def (H : Matrix (n × ι) (n × ι) 𝕜) :
    blockPinch H = Matrix.of fun (i, k) (j, l) ↦ if k = l then H (i, k) (j, l) else 0 := by
  rfl

@[simp]
theorem blockPinch_apply (H : Matrix (n × ι) (n × ι) 𝕜) (p q : n × ι) :
    blockPinch H p q = if p.2 = q.2 then H p q else 0 := by
  rfl

/-- `blockPinch H` coincides with `blockDiagonal` of the diagonal blocks of `H`. -/
theorem blockPinch_eq_blockDiagonal (H : Matrix (n × ι) (n × ι) 𝕜) :
    blockPinch H = blockDiagonal (fun k : ι ↦ Matrix.of fun i j : n ↦ H (i, k) (j, k)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hkl : k = l
  · subst hkl
    simp [blockDiagonal_apply]
  · simp [blockDiagonal_apply, hkl]

@[simp]
theorem blockPinch_blockDiagonal (M : ι → Matrix n n 𝕜) :
    blockPinch (blockDiagonal M) = blockDiagonal M := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hkl : k = l <;> simp [blockDiagonal_apply, hkl]

theorem isHermitian_blockPinch {H : Matrix (n × ι) (n × ι) 𝕜} (hH : H.IsHermitian) :
    (blockPinch H).IsHermitian := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hkl : k = l
  · subst hkl
    simpa [conjTranspose_apply] using hH.apply (i, k) (j, k)
  · have hlk : l ≠ k := fun h ↦ hkl h.symm
    simp [conjTranspose_apply, hkl, hlk]

variable [DecidableEq n]

/-- The sign-diagonal unitary matrix $U_\varepsilon = \bigoplus_{k \in \iota} (\pm I_n)$ indexed by
a sign choice $\varepsilon : \iota \to \mathrm{Bool}$. -/
def pinchSignUnitary (ε : ι → Bool) : Matrix (n × ι) (n × ι) 𝕜 :=
  blockDiagonal (fun k : ι ↦ if ε k then (1 : Matrix n n 𝕜) else -1)

/-- Definitional expansion of `pinchSignUnitary`. -/
theorem pinchSignUnitary_def (ε : ι → Bool) :
    pinchSignUnitary (n := n) (𝕜 := 𝕜) ε =
      blockDiagonal (fun k : ι ↦ if ε k then (1 : Matrix n n 𝕜) else -1) := by
  rfl

theorem isHermitian_pinchSignUnitary (ε : ι → Bool) :
    (pinchSignUnitary (n := n) (𝕜 := 𝕜) ε).IsHermitian := by
  rw [pinchSignUnitary_def]
  refine isHermitian_blockDiagonal fun k ↦ ?_
  have hneg : (-1 : Matrix n n 𝕜).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_neg, conjTranspose_one]
  by_cases h : ε k <;> simp [h, isHermitian_one, hneg]

@[simp]
theorem pinchSignUnitary_true :
    pinchSignUnitary (n := n) (𝕜 := 𝕜) (fun _ : ι ↦ true) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hkl : k = l <;> simp [pinchSignUnitary_def, blockDiagonal_apply, Matrix.one_apply, hkl]

variable [Fintype n] [Fintype ι]

theorem pinchSignUnitary_mul_self (ε : ι → Bool) :
    pinchSignUnitary (n := n) (𝕜 := 𝕜) ε * pinchSignUnitary ε = 1 := by
  rw [pinchSignUnitary_def, ← blockDiagonal_mul, ← pinchSignUnitary_true, pinchSignUnitary_def]
  congr 1
  ext1 k
  by_cases h : ε k <;> simp [h]

theorem pinchSignUnitary_mem_unitaryGroup (ε : ι → Bool) :
    pinchSignUnitary (n := n) (𝕜 := 𝕜) ε ∈ Matrix.unitaryGroup (n × ι) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, (isHermitian_pinchSignUnitary ε).eq]
  exact pinchSignUnitary_mul_self ε

private lemma pinchSignUnitary_conj_apply (H : Matrix (n × ι) (n × ι) 𝕜) (ε : ι → Bool)
    (p q : n × ι) :
    ((pinchSignUnitary (n := n) (𝕜 := 𝕜) ε)ᴴ * H *
        pinchSignUnitary (n := n) (𝕜 := 𝕜) ε) p q =
      (if ε p.2 then (1 : 𝕜) else -1) * H p q * (if ε q.2 then (1 : 𝕜) else -1) := by
  rcases p with ⟨i, k⟩
  rcases q with ⟨j, l⟩
  rw [(isHermitian_pinchSignUnitary ε).eq]
  have h1 : ∀ (X : Matrix (n × ι) (n × ι) 𝕜) (a b : n × ι),
      (pinchSignUnitary (n := n) (𝕜 := 𝕜) ε * X) a b =
        (if ε a.2 then (1 : 𝕜) else -1) * X a b := fun X ⟨i', k'⟩ b ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i']
    · rw [Finset.sum_eq_single k']
      · by_cases hε : ε k' <;> simp [pinchSignUnitary_def, blockDiagonal_apply, hε]
      · intro k'' _ hk''
        simp [pinchSignUnitary_def, blockDiagonal_apply, hk''.symm]
      · simp
    · intro i'' _ hi''
      refine Finset.sum_eq_zero fun k'' _ ↦ ?_
      by_cases hk'' : k' = k''
      · subst hk''
        by_cases hε : ε k' <;>
          simp [pinchSignUnitary_def, blockDiagonal_apply, hi''.symm, hε]
      · simp [pinchSignUnitary_def, blockDiagonal_apply, hk'']
    · simp
  have h2 : ∀ (X : Matrix (n × ι) (n × ι) 𝕜) (a b : n × ι),
      (X * pinchSignUnitary (n := n) (𝕜 := 𝕜) ε) a b =
        X a b * (if ε b.2 then (1 : 𝕜) else -1) := fun X a ⟨j', l'⟩ ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j']
    · rw [Finset.sum_eq_single l']
      · by_cases hε : ε l' <;> simp [pinchSignUnitary_def, blockDiagonal_apply, hε]
      · intro l'' _ hl''
        simp [pinchSignUnitary_def, blockDiagonal_apply, hl'']
      · simp
    · intro j'' _ hj''
      refine Finset.sum_eq_zero fun l'' _ ↦ ?_
      by_cases hl'' : l'' = l'
      · subst hl''
        by_cases hε : ε l'' <;>
          simp [pinchSignUnitary_def, blockDiagonal_apply, hj'', hε]
      · simp [pinchSignUnitary_def, blockDiagonal_apply, hl'']
    · simp
  rw [h2, h1]

/-- **Unitary-average pinching formula** (Section 3, lines 315–317):
$\mathcal{E}(H)$ is the average over $\varepsilon \in \{\pm 1\}^\iota$ of the unitary conjugates
$U_\varepsilon^* H U_\varepsilon$, one of which ($\varepsilon \equiv \mathrm{true}$) is $H$
itself. -/
theorem blockPinch_eq_sum_pinchSignUnitary (H : Matrix (n × ι) (n × ι) 𝕜) :
    blockPinch H =
      ((2 ^ Fintype.card ι : 𝕜)⁻¹) •
        ∑ ε : ι → Bool,
          (pinchSignUnitary (n := n) (𝕜 := 𝕜) ε)ᴴ * H *
            pinchSignUnitary (n := n) (𝕜 := 𝕜) ε := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [blockPinch_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hterm :
      (∑ ε : ι → Bool,
          ((pinchSignUnitary (n := n) (𝕜 := 𝕜) ε)ᴴ * H *
            pinchSignUnitary (n := n) (𝕜 := 𝕜) ε) (i, k) (j, l)) =
        ∑ ε : ι → Bool,
          (if ε k then (1 : 𝕜) else -1) * H (i, k) (j, l) * (if ε l then (1 : 𝕜) else -1) :=
    Finset.sum_congr rfl fun ε _ ↦ pinchSignUnitary_conj_apply H ε (i, k) (j, l)
  rw [hterm]
  by_cases hkl : k = l
  · subst hkl
    have hsq :
        (∑ ε : ι → Bool,
            (if ε k then (1 : 𝕜) else -1) * H (i, k) (j, k) * (if ε k then (1 : 𝕜) else -1)) =
          (2 : 𝕜) ^ Fintype.card ι * H (i, k) (j, k) := by
      have h1 :
          (∑ ε : ι → Bool,
            (if ε k then (1 : 𝕜) else -1) * H (i, k) (j, k) * (if ε k then (1 : 𝕜) else -1)) =
          ∑ _ : ι → Bool, H (i, k) (j, k) :=
        Finset.sum_congr rfl fun ε _ ↦ by by_cases h : ε k <;> simp [h]
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp only [↓reduceIte, hsq]
    have hpow : (2 : 𝕜) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hpow, one_mul]
  · simp only [hkl, ↓reduceIte]
    let flip : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun ε ↦ Function.update ε l (!ε l)
        invFun := fun ε ↦ Function.update ε l (!ε l)
        left_inv := fun ε ↦ by ext m; by_cases hml : m = l <;> simp [hml]
        right_inv := fun ε ↦ by ext m; by_cases hml : m = l <;> simp [hml] }
    have hsum_neg :
        (∑ ε : ι → Bool,
          (if ε k then (1 : 𝕜) else -1) * H (i, k) (j, l) * (if ε l then (1 : 𝕜) else -1)) =
        -(∑ ε : ι → Bool,
          (if ε k then (1 : 𝕜) else -1) * H (i, k) (j, l) * (if ε l then (1 : 𝕜) else -1)) := by
      conv_lhs =>
        rw [← Equiv.sum_comp flip]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      have hfk : flip ε k = ε k := Function.update_of_ne hkl _ _
      have hfl : flip ε l = !ε l := Function.update_self l (!ε l) ε
      rw [hfk, hfl]
      cases ε l <;> simp
    have hsum0 :
        (∑ ε : ι → Bool,
          (if ε k then (1 : 𝕜) else -1) * H (i, k) (j, l) * (if ε l then (1 : 𝕜) else -1)) = 0 := by
      have h2 : (2 : 𝕜) * (∑ ε : ι → Bool,
          (if ε k then (1 : 𝕜) else -1) * H (i, k) (j, l) * (if ε l then (1 : 𝕜) else -1)) = 0 := by
        rw [two_mul]
        exact add_eq_zero_iff_eq_neg.mpr hsum_neg
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hsum0, mul_zero]

omit [DecidableEq n] [Fintype n] [Fintype ι] in
/-- If $H$ is positive semidefinite, then its block-diagonal pinching $\mathcal{E}(H)$ is positive
semidefinite. -/
theorem posSemidef_blockPinch [Finite n] [Finite ι]
    {H : Matrix (n × ι) (n × ι) 𝕜} (hH : H.PosSemidef) :
    (blockPinch H).PosSemidef := by
  classical
  cases nonempty_fintype n
  cases nonempty_fintype ι
  rw [blockPinch_eq_sum_pinchSignUnitary]
  have hsum :
      (∑ ε : ι → Bool,
        (pinchSignUnitary (n := n) (𝕜 := 𝕜) ε)ᴴ * H *
          pinchSignUnitary (n := n) (𝕜 := 𝕜) ε).PosSemidef :=
    posSemidef_sum _ fun ε _ ↦
      hH.conjTranspose_mul_mul_same (pinchSignUnitary (n := n) (𝕜 := 𝕜) ε)
  have h2 : ((2 ^ Fintype.card ι : 𝕜)⁻¹) = (((2 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) := by
    push_cast
    rfl
  rw [h2, ← RCLike.real_smul_eq_coe_smul]
  exact hsum.smul (by positivity)

private lemma schattenNorm_sum_le {α : Type*} (s : Finset α)
    (f : α → Matrix (n × ι) (n × ι) 𝕜) {p : ℝ} (hp : 1 ≤ p) :
    schattenNorm p (∑ a ∈ s, f a) ≤ ∑ a ∈ s, schattenNorm p (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [schattenNorm_zero (zero_lt_one.trans_le hp)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have htri := schattenNorm_add_le hp (f a) (∑ b ∈ s, f b)
    linarith

/-- **Pinching Schatten $p$-norm inequality** (Section 3, line 319):
For every $H \in \mathbb{M}_{n \times \iota}(\mathbb{K})$ and $1 \le p < \infty$,
$$\|\mathcal{E}(H)\|_p \le \|H\|_p.$$ -/
theorem schattenNorm_blockPinch_le {p : ℝ} (hp : 1 ≤ p) (H : Matrix (n × ι) (n × ι) 𝕜) :
    schattenNorm p (blockPinch H) ≤ schattenNorm p H := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [blockPinch_eq_sum_pinchSignUnitary, schattenNorm_smul hp0]
  have hnorm : ‖((2 ^ Fintype.card ι : 𝕜)⁻¹)‖ = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
    rw [norm_inv, norm_pow, RCLike.norm_ofNat]
  rw [hnorm]
  have hunit : ∀ ε : ι → Bool,
      schattenNorm p
        ((pinchSignUnitary (n := n) (𝕜 := 𝕜) ε)ᴴ * H *
          pinchSignUnitary (n := n) (𝕜 := 𝕜) ε) = schattenNorm p H :=
    fun ε ↦ by
      let U : Matrix.unitaryGroup (n × ι) 𝕜 :=
        ⟨pinchSignUnitary (n := n) (𝕜 := 𝕜) ε, pinchSignUnitary_mem_unitaryGroup ε⟩
      rw [(isHermitian_pinchSignUnitary ε).eq]
      change schattenNorm p ((U : Matrix (n × ι) (n × ι) 𝕜) * H * (U : Matrix (n × ι) (n × ι) 𝕜)) =
        schattenNorm p H
      rw [Matrix.mul_assoc, schattenNorm_unitary_mul, schattenNorm_mul_unitary]
  calc ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        schattenNorm p (∑ ε : ι → Bool,
          (pinchSignUnitary (n := n) (𝕜 := 𝕜) ε)ᴴ * H *
            pinchSignUnitary (n := n) (𝕜 := 𝕜) ε)
      ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ ε : ι → Bool,
            schattenNorm p ((pinchSignUnitary (n := n) (𝕜 := 𝕜) ε)ᴴ * H *
              pinchSignUnitary (n := n) (𝕜 := 𝕜) ε) :=
        mul_le_mul_of_nonneg_left (schattenNorm_sum_le Finset.univ _ hp) (by positivity)
    _ = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ((2 : ℝ) ^ Fintype.card ι * schattenNorm p H) := by
        simp [hunit]
    _ = schattenNorm p H := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The squared Hilbert–Schmidt norm of a matrix equals the sum of squared norms of its entries:
$\|M\|_2^2 = \sum_{p, q} \|M_{p, q}\|^2$. -/
theorem schattenNorm_two_sq_eq_sum_norm_sq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β 𝕜) :
    schattenNorm 2 M ^ 2 = ∑ p : α, ∑ q : β, ‖M p q‖ ^ 2 := by
  rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hmul : star (M p q) * M p q = ((‖M p q‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [hmul, RCLike.ofReal_re]

/-- **Hilbert–Schmidt Pythagorean identity for block pinching**:
$\|H\|_2^2 = \|\mathcal{E}(H)\|_2^2 + \|H - \mathcal{E}(H)\|_2^2$. -/
theorem schattenNorm_two_sq_eq_blockPinch_add_sub (H : Matrix (n × ι) (n × ι) 𝕜) :
    schattenNorm 2 H ^ 2 =
      schattenNorm 2 (blockPinch H) ^ 2 + schattenNorm 2 (H - blockPinch H) ^ 2 := by
  rw [schattenNorm_two_sq_eq_sum_norm_sq H, schattenNorm_two_sq_eq_sum_norm_sq (blockPinch H),
    schattenNorm_two_sq_eq_sum_norm_sq (H - blockPinch H), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hpq : p.2 = q.2 <;> simp [blockPinch_apply, hpq]

private lemma eq_of_isAntitoneRobinHoodStep_of_sum_comp_eq {N : ℕ} {u v : Fin N → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hstep : TauCeti.IsAntitoneRobinHoodStep u v)
    (hf : StrictConvexOn ℝ I f) (hu : ∀ k, u k ∈ I)
    (hsum : ∑ k : Fin N, f (v k) = ∑ k : Fin N, f (u k)) :
    v = u := by
  rcases TauCeti.isAntitoneRobinHoodStep_iff.mp hstep with
    ⟨_, hv_anti, i, j, δ, hij, hδ, hδ', rfl⟩
  have hij_ne : i ≠ j := ne_of_lt hij
  rcases eq_or_lt_of_le hδ with hδ0 | hδ_pos
  · subst hδ0
    ext k
    by_cases hki : k = i
    · subst hki; simp [hij_ne]
    · by_cases hkj : k = j
      · subst hkj; simp [hij_ne]
      · simp [TauCeti.robinHood_apply_of_ne u hki hkj]
  · rcases eq_or_lt_of_le hδ' with hδ_eq | hδ_lt
    · have hvi : TauCeti.robinHood u i j δ i = u j := by
        rw [TauCeti.robinHood_apply_left u hij_ne, hδ_eq, sub_sub_cancel]
      have hvj : TauCeti.robinHood u i j δ j = u i := by
        rw [TauCeti.robinHood_apply_right u hij_ne, hδ_eq, add_sub_cancel]
      have hle := hv_anti (le_of_lt hij)
      rw [hvi, hvj] at hle
      linarith
    · exfalso
      have hdiff_pos : 0 < u i - u j := lt_trans hδ_pos hδ_lt
      have hui_ne : u i ≠ u j := ne_of_gt (sub_pos.mp hdiff_pos)
      set t : ℝ := 1 - δ / (u i - u j)
      have ht_pos : 0 < t := sub_pos.mpr ((div_lt_one hdiff_pos).mpr hδ_lt)
      have h1t_pos : 0 < 1 - t := by
        have : 1 - t = δ / (u i - u j) := sub_sub_cancel 1 _
        rw [this]
        exact div_pos hδ_pos hdiff_pos
      have ht_sum : t + (1 - t) = 1 := add_sub_cancel t 1
      have hconv_i : t * u i + (1 - t) * u j = u i - δ := by
        simp only [t]
        field_simp [ne_of_gt hdiff_pos]
        ring
      have hconv_j : (1 - t) * u i + t * u j = u j + δ := by
        simp only [t]
        field_simp [ne_of_gt hdiff_pos]
        ring
      have hlt_i : f (u i - δ) < t * f (u i) + (1 - t) * f (u j) := by
        simpa [smul_eq_mul, hconv_i] using hf.2 (hu i) (hu j) hui_ne ht_pos h1t_pos ht_sum
      have hlt_j : f (u j + δ) < (1 - t) * f (u i) + t * f (u j) := by
        simpa [smul_eq_mul, hconv_j] using
          hf.2 (hu i) (hu j) hui_ne h1t_pos ht_pos (by linarith)
      let s : Finset (Fin N) := (Finset.univ.erase i).erase j
      have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
      have hsplit : ∀ g : Fin N → ℝ,
          (∑ k : Fin N, g k) = g i + (g j + ∑ k ∈ s, g k) := fun g ↦ by
        rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) g hj_mem]
      have hs_eq : (∑ k ∈ s, f (TauCeti.robinHood u i j δ k)) = ∑ k ∈ s, f (u k) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [TauCeti.robinHood_apply_of_ne u hki hkj]
      have hsum' := hsum
      rw [hsplit (fun k ↦ f (TauCeti.robinHood u i j δ k)), hsplit (fun k ↦ f (u k)),
        TauCeti.robinHood_apply_left u hij_ne, TauCeti.robinHood_apply_right u hij_ne,
        hs_eq] at hsum'
      linarith

/-- **Strict Karamata equality theorem**: if $x, y : \mathrm{Fin}\,N \to \mathbb{R}$ are antitone
with $x \prec y$ (`TauCeti.MajorizedBy x y`), $f$ is strictly convex on a convex set $I$ containing
all coordinates of $y$, and $\sum_i f(x_i) = \sum_i f(y_i)$, then $x = y$. -/
theorem eq_of_majorizedBy_of_sum_comp_eq_of_strictConvexOn {N : ℕ} {x y : Fin N → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hx : Antitone x) (hy : Antitone y)
    (hxy : TauCeti.MajorizedBy x y) (hf : StrictConvexOn ℝ I f) (hyI : ∀ i, y i ∈ I)
    (hsum : ∑ i : Fin N, f (x i) = ∑ i : Fin N, f (y i)) :
    x = y := by
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy hx hy hxy
  have huI : ∀ k : Fin (m + 1), ∀ i : Fin N, u k i ∈ I := by
    intro k
    induction k using Fin.induction with
    | zero =>
      rw [hu0]
      exact hyI
    | succ k ih =>
      exact (hustep k).majorizedBy.mem_of_convex hf.1 ih
  have hchain : ∀ (r : ℕ) (hr : r ≤ m),
      ∑ i : Fin N, f (u ⟨r, Nat.lt_succ_of_le hr⟩ i) = ∑ i : Fin N, f (u 0 i) →
        u ⟨r, Nat.lt_succ_of_le hr⟩ = u 0 := by
    intro r
    induction r with
    | zero =>
      intro _ _
      rfl
    | succ r ihr =>
      intro hr hsum_r
      have hr' : r ≤ m := Nat.le_of_succ_le hr
      let k : Fin m := ⟨r, hr⟩
      have hstep_k : TauCeti.IsAntitoneRobinHoodStep (u k.castSucc) (u k.succ) := hustep k
      have hle_k : ∑ i : Fin N, f (u k.succ i) ≤ ∑ i : Fin N, f (u k.castSucc i) :=
        hstep_k.majorizedBy.sum_comp_le_of_convexOn hf.convexOn (huI k.castSucc)
      have hle_prev : ∀ (q : ℕ) (hq : q ≤ m),
          ∑ i : Fin N, f (u ⟨q, Nat.lt_succ_of_le hq⟩ i) ≤ ∑ i : Fin N, f (u 0 i) := by
        intro q
        induction q with
        | zero =>
          intro _
          exact le_rfl
        | succ q ihq =>
          intro hq
          have hq' : q ≤ m := Nat.le_of_succ_le hq
          let kq : Fin m := ⟨q, hq⟩
          exact ((hustep kq).majorizedBy.sum_comp_le_of_convexOn
            hf.convexOn (huI kq.castSucc)).trans (ihq hq')
      have hle_r : ∑ i : Fin N, f (u k.castSucc i) ≤ ∑ i : Fin N, f (u 0 i) :=
        hle_prev r hr'
      have heq_k : ∑ i : Fin N, f (u k.succ i) = ∑ i : Fin N, f (u k.castSucc i) :=
        le_antisymm hle_k (hsum_r ▸ hle_r)
      have heq_r : ∑ i : Fin N, f (u k.castSucc i) = ∑ i : Fin N, f (u 0 i) :=
        le_antisymm hle_r (heq_k ▸ hsum_r.ge)
      have huk : u k.succ = u k.castSucc :=
        eq_of_isAntitoneRobinHoodStep_of_sum_comp_eq hstep_k hf (huI k.castSucc) heq_k
      exact huk.trans (ihr hr' heq_r)
  have hsum_last : ∑ i : Fin N, f (u (Fin.last m) i) = ∑ i : Fin N, f (u 0 i) := by
    rw [hulast, hu0]
    exact hsum
  have hlast : u (Fin.last m) = u 0 := hchain m le_rfl hsum_last
  rw [← hulast, hlast, hu0]

/-- For a positive semidefinite matrix $M$ and $0 < p$,
$\|M\|_p^p = \sum_i (\lambda_i(M))^p$. -/
theorem schattenNorm_rpow_eq_sum_eigenvalues₀_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α 𝕜} (hM : M.PosSemidef) {p : ℝ} (hp : 0 < p) :
    schattenNorm p M ^ p = ∑ i : Fin (Fintype.card α), (hM.isHermitian.eigenvalues₀ i) ^ p := by
  have hnonneg :
      0 ≤ ∑ i : Fin (Fintype.card α), (M.toEuclideanLin.singularValues i) ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (M.toEuclideanLin.singularValues_nonneg i) p
  rw [schattenNorm_def, ← Real.rpow_mul hnonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singularValues_toEuclideanLin_of_posSemidef hM i]

/-- For a positive semidefinite matrix $M$ and $0 < p$,
$\|M\|_p^p = \mathrm{re}\,\mathrm{Tr}(\mathrm{cfc}\,(t \mapsto t^p)\,M)$. -/
theorem schattenNorm_rpow_eq_re_trace_cfc_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α 𝕜} (hM : M.PosSemidef) {p : ℝ} (hp : 0 < p) :
    schattenNorm p M ^ p = RCLike.re (cfc (fun t : ℝ ↦ t ^ p) M).trace := by
  rw [schattenNorm_rpow_eq_sum_eigenvalues₀_of_posSemidef hM hp,
    hM.isHermitian.trace_cfc, map_sum]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))
  refine Fintype.sum_equiv e (fun k ↦ (hM.isHermitian.eigenvalues₀ k) ^ p)
    (fun i ↦ RCLike.re (((hM.isHermitian.eigenvalues i) ^ p : ℝ) : 𝕜)) fun k ↦ ?_
  rw [RCLike.ofReal_re, hM.isHermitian.eigenvalues_apply_equivOfCardEq]

omit [DecidableEq ι] [DecidableEq n] [Fintype n] [Fintype ι] in
private def prodBlockEmb (k : ι) : n ↪ n × ι :=
  ⟨fun i ↦ (i, k), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩

omit [DecidableEq ι] [DecidableEq n] in
private def prodBlockLinIso (k : ι) : EuclideanSpace 𝕜 n →ₗᵢ[𝕜] EuclideanSpace 𝕜 (n × ι) :=
  LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (prodBlockEmb k)

omit [DecidableEq ι] [DecidableEq n] in
private lemma prodBlockLinIso_apply_self (k : ι) (x : EuclideanSpace 𝕜 n) (i : n) :
    (prodBlockLinIso (𝕜 := 𝕜) k x).ofLp (i, k) = x.ofLp i :=
  LinearIsometry.piLpExtendByZero_apply_apply (prodBlockEmb k) x i

omit [DecidableEq ι] [DecidableEq n] in
private lemma prodBlockLinIso_apply_ne {k l : ι} (hkl : l ≠ k) (x : EuclideanSpace 𝕜 n) (i : n) :
    (prodBlockLinIso (𝕜 := 𝕜) k x).ofLp (i, l) = 0 := by
  refine LinearIsometry.piLpExtendByZero_apply_eq_zero ?_ x
  rintro ⟨j, hj⟩
  exact hkl (Prod.ext_iff.mp hj).2.symm

omit [DecidableEq ι] [DecidableEq n] in
private lemma sum_mul_prodBlockLinIso (k : ι) (x : EuclideanSpace 𝕜 n) (f : n × ι → 𝕜) :
    ∑ p : n × ι, f p * (prodBlockLinIso (𝕜 := 𝕜) k x).ofLp p =
      ∑ i : n, f (i, k) * x.ofLp i := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [prodBlockLinIso_apply_self]
  · intro l _ hlk
    exact Finset.sum_eq_zero fun i _ ↦ by rw [prodBlockLinIso_apply_ne hlk, mul_zero]
  · simp

omit [DecidableEq ι] [DecidableEq n] in
private lemma inner_prodBlockLinIso_of_ne {k l : ι} (hkl : k ≠ l) (x y : EuclideanSpace 𝕜 n) :
    ⟪prodBlockLinIso (𝕜 := 𝕜) k x, prodBlockLinIso (𝕜 := 𝕜) l y⟫_𝕜 = 0 := by
  classical
  simp only [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun ⟨i, m⟩ _ ↦ ?_
  by_cases hmk : m = k
  · subst hmk
    rw [prodBlockLinIso_apply_ne hkl, inner_zero_right]
  · rw [prodBlockLinIso_apply_ne hmk, inner_zero_left]

omit [DecidableEq ι] [DecidableEq n] in
private lemma orthonormal_prodBlockLinIso {α : Type*} {f : ι → α → EuclideanSpace 𝕜 n}
    (hf : ∀ k, Orthonormal 𝕜 (f k)) :
    Orthonormal 𝕜 (fun p : α × ι ↦ prodBlockLinIso (𝕜 := 𝕜) p.2 (f p.2 p.1)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  by_cases hk : k₁ = k₂
  · subst hk
    rw [LinearIsometry.inner_map_map, orthonormal_iff_ite.mp (hf k₁) a₁ a₂]
    simp [Prod.ext_iff]
  · rw [inner_prodBlockLinIso_of_ne hk]
    simp [Prod.ext_iff, hk]

private lemma inner_prodBlockLinIso_toEuclideanLin_prodBlockLinIso
    (H : Matrix (n × ι) (n × ι) 𝕜) (k : ι) (y x : EuclideanSpace 𝕜 n) :
    ⟪prodBlockLinIso (𝕜 := 𝕜) k y, H.toEuclideanLin (prodBlockLinIso (𝕜 := 𝕜) k x)⟫_𝕜 =
      ⟪y, (Matrix.of fun i j ↦ H (i, k) (j, k)).toEuclideanLin x⟫_𝕜 := by
  have hact : ∀ i : n, (H.toEuclideanLin (prodBlockLinIso (𝕜 := 𝕜) k x)).ofLp (i, k) =
      ((Matrix.of fun r s ↦ H (r, k) (s, k)).toEuclideanLin x).ofLp i := fun i ↦ by
    simp only [toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact sum_mul_prodBlockLinIso k x (H (i, k))
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [prodBlockLinIso_apply_self, hact i]
  · intro l _ hlk
    exact Finset.sum_eq_zero fun i _ ↦ by rw [prodBlockLinIso_apply_ne hlk, inner_zero_left]
  · simp

private lemma toEuclideanLin_blockDiagonal_prodBlockLinIso
    (M : ι → Matrix n n 𝕜) (k : ι) (x : EuclideanSpace 𝕜 n) :
    (blockDiagonal M).toEuclideanLin (prodBlockLinIso (𝕜 := 𝕜) k x) =
      prodBlockLinIso (𝕜 := 𝕜) k ((M k).toEuclideanLin x) := by
  ext ⟨i, l⟩
  have hsum : ((blockDiagonal M).toEuclideanLin (prodBlockLinIso (𝕜 := 𝕜) k x)).ofLp (i, l) =
      ∑ j : n, (blockDiagonal M) (i, l) (j, k) * x.ofLp j := by
    simp only [toLpLin_apply, Matrix.mulVec, dotProduct]
    exact sum_mul_prodBlockLinIso k x ((blockDiagonal M) (i, l))
  change ((blockDiagonal M).toEuclideanLin (prodBlockLinIso (𝕜 := 𝕜) k x)).ofLp (i, l) =
    (prodBlockLinIso (𝕜 := 𝕜) k ((M k).toEuclideanLin x)).ofLp (i, l)
  rw [hsum]
  by_cases hlk : l = k
  · subst hlk
    rw [prodBlockLinIso_apply_self]
    simp [toLpLin_apply, Matrix.mulVec, dotProduct, blockDiagonal_apply]
  · rw [prodBlockLinIso_apply_ne hlk]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [blockDiagonal_apply, hlk]

omit [DecidableEq n] [Fintype n] [Fintype ι] in
private lemma conjTranspose_blockDiagonal (M : ι → Matrix n n 𝕜) :
    (blockDiagonal M)ᴴ = blockDiagonal (fun k ↦ (M k)ᴴ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hkl : k = l
  · subst hkl
    simp [conjTranspose_apply, blockDiagonal_apply]
  · have hlk : l ≠ k := fun h ↦ hkl h.symm
    simp [conjTranspose_apply, blockDiagonal_apply, hkl, hlk]

private lemma gram_blockDiagonal_prodBlockLinIso
    (M : ι → Matrix n n 𝕜) (k : ι) (x : EuclideanSpace 𝕜 n) :
    (LinearMap.adjoint (blockDiagonal M).toEuclideanLin ∘ₗ
        (blockDiagonal M).toEuclideanLin) (prodBlockLinIso (𝕜 := 𝕜) k x) =
      prodBlockLinIso (𝕜 := 𝕜) k
        ((LinearMap.adjoint (M k).toEuclideanLin ∘ₗ (M k).toEuclideanLin) x) := by
  simp only [LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_blockDiagonal, toEuclideanLin_blockDiagonal_prodBlockLinIso]

private lemma exists_orthonormal_pinch_singular_pair (H : Matrix (n × ι) (n × ι) 𝕜) :
    ∃ (u v : Fin (Fintype.card (n × ι)) → EuclideanSpace 𝕜 (n × ι)),
      Orthonormal 𝕜 u ∧ Orthonormal 𝕜 v ∧
        ∀ i : Fin (Fintype.card (n × ι)),
          ⟪u i, H.toEuclideanLin (v i)⟫_𝕜 =
            ((blockPinch H).toEuclideanLin.singularValues i : 𝕜) := by
  let M : ι → Matrix n n 𝕜 := fun k ↦ Matrix.of fun i j ↦ H (i, k) (j, k)
  have hE_eq : blockPinch H = blockDiagonal M := blockPinch_eq_blockDiagonal H
  let d : ℕ := Module.finrank 𝕜 (EuclideanSpace 𝕜 n)
  let N : ℕ := Fintype.card (n × ι)
  let vBlk : ∀ k : ι, OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 n) :=
    fun k ↦ (M k).toEuclideanLin.rightSingularBasis
  choose wBlk hwBlk using fun k : ι ↦
    (M k).toEuclideanLin.exists_orthonormalBasis_apply_eq_leftSingularVector
  have hinner_blk (k : ι) (r : Fin d) :
      ⟪wBlk k r, (M k).toEuclideanLin (vBlk k r)⟫_𝕜 =
        ((M k).toEuclideanLin.singularValues r : 𝕜) := by
    rw [LinearMap.apply_rightSingularBasis]
    rcases eq_or_ne ((M k).toEuclideanLin.singularValues r) 0 with hσ | hσ
    · simp [hσ]
    · rw [inner_smul_right, ← hwBlk k r r rfl hσ, inner_self_eq_norm_sq_to_K,
        (wBlk k).norm_eq_one r]
      simp
  let V : Fin d × ι → EuclideanSpace 𝕜 (n × ι) :=
    fun rk ↦ prodBlockLinIso (𝕜 := 𝕜) rk.2 (vBlk rk.2 rk.1)
  let W : Fin d × ι → EuclideanSpace 𝕜 (n × ι) :=
    fun rk ↦ prodBlockLinIso (𝕜 := 𝕜) rk.2 (wBlk rk.2 rk.1)
  have hV_ortho : Orthonormal 𝕜 V :=
    orthonormal_prodBlockLinIso (α := Fin d) (f := fun k r ↦ vBlk k r)
      (fun k ↦ (vBlk k).orthonormal)
  have hW_ortho : Orthonormal 𝕜 W :=
    orthonormal_prodBlockLinIso (α := Fin d) (f := fun k r ↦ wBlk k r)
      (fun k ↦ (wBlk k).orthonormal)
  have hcard_eq : Fintype.card (Fin N) = Fintype.card (Fin d × ι) := by
    simp [N, d, finrank_euclideanSpace]
  let eIdx : Fin N ≃ Fin d × ι := Fintype.equivOfCardEq hcard_eq
  let μ₀ : Fin N → ℝ := fun j ↦ (M (eIdx j).2).toEuclideanLin.singularValues (eIdx j).1
  let σ : Equiv.Perm (Fin N) := Tuple.sortDesc μ₀
  let π : Fin N ≃ Fin d × ι := σ.trans eIdx
  let μ : Fin N → ℝ := fun i ↦ (M (π i).2).toEuclideanLin.singularValues (π i).1
  have hμ_anti : Antitone μ := Tuple.antitone_sortDesc μ₀
  have hμ_nonneg : ∀ i : Fin N, 0 ≤ μ i :=
    fun i ↦ (M (π i).2).toEuclideanLin.singularValues_nonneg _
  have hμsq_anti : Antitone fun i : Fin N ↦ μ i ^ 2 :=
    fun _ _ hij ↦ pow_le_pow_left₀ (hμ_nonneg _) (hμ_anti hij) 2
  let u : Fin N → EuclideanSpace 𝕜 (n × ι) := W ∘ π
  let v : Fin N → EuclideanSpace 𝕜 (n × ι) := V ∘ π
  have hu_ortho : Orthonormal 𝕜 u := hW_ortho.comp π π.injective
  have hv_ortho : Orthonormal 𝕜 v := hV_ortho.comp π π.injective
  have hv_span : ⊤ ≤ Submodule.span 𝕜 (Set.range v) :=
    (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_euclideanSpace])).ge
  let bv : OrthonormalBasis (Fin N) 𝕜 (EuclideanSpace 𝕜 (n × ι)) :=
    OrthonormalBasis.mk hv_ortho hv_span
  have hbv_eq : ∀ i : Fin N, bv i = v i :=
    fun i ↦ congrFun (OrthonormalBasis.coe_mk hv_ortho hv_span) i
  have hV_eig (p : Fin d × ι) :
      (LinearMap.adjoint (blockPinch H).toEuclideanLin ∘ₗ
          (blockPinch H).toEuclideanLin) (V p) =
        (((M p.2).toEuclideanLin.singularValues p.1 ^ 2 : ℝ) : 𝕜) • V p := by
    dsimp only [V]
    rw [hE_eq, gram_blockDiagonal_prodBlockLinIso,
      (M p.2).toEuclideanLin.adjoint_comp_self_rightSingularBasis p.1, map_smul]
  have hbv_eigen : ∀ i : Fin N,
      (LinearMap.adjoint (blockPinch H).toEuclideanLin ∘ₗ
          (blockPinch H).toEuclideanLin) (bv i) =
        ((μ i ^ 2 : ℝ) : 𝕜) • bv i := fun i ↦ by
    rw [hbv_eq i]
    exact hV_eig (π i)
  have hE_sv : ∀ i : Fin N, (blockPinch H).toEuclideanLin.singularValues i = μ i := fun i ↦ by
    have hsq := (blockPinch H).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      bv hμsq_anti hbv_eigen i
    exact (sq_eq_sq₀ ((blockPinch H).toEuclideanLin.singularValues_nonneg _) (hμ_nonneg i)).mp hsq
  refine ⟨u, v, hu_ortho, hv_ortho, fun i ↦ ?_⟩
  rw [hE_sv i]
  dsimp only [u, v, Function.comp_apply, W, V, μ]
  rw [inner_prodBlockLinIso_toEuclideanLin_prodBlockLinIso, hinner_blk]

/-- **Pinching Schatten $p$-norm equality characterization** (Section 3, lines 322–324):
For $1 < p < \infty$ and every matrix $H \in \mathbb{M}_{n \times \iota}(\mathbb{K})$,
$$\|\mathcal{E}(H)\|_p = \|H\|_p \iff H = \mathcal{E}(H).$$ -/
theorem schattenNorm_blockPinch_eq_iff {p : ℝ} (hp : 1 < p) (H : Matrix (n × ι) (n × ι) 𝕜) :
    schattenNorm p (blockPinch H) = schattenNorm p H ↔ H = blockPinch H := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨fun heq ↦ ?_, fun hEq ↦ by rw [← hEq]⟩
  set E : Matrix (n × ι) (n × ι) 𝕜 := blockPinch H
  by_cases hE0 : E = 0
  · have hnormE0 : schattenNorm p E = 0 := by rw [hE0, schattenNorm_zero hp0]
    have hnormH0 : schattenNorm p H = 0 := by rw [← heq, hnormE0]
    have hH0 : H = 0 := (schattenNorm_eq_zero_iff hp0).mp hnormH0
    rw [hH0, hE0]
  have hsE_pos : 0 < schattenNorm p E :=
    lt_of_le_of_ne (schattenNorm_nonneg p E)
      (Ne.symm ((schattenNorm_eq_zero_iff hp0).not.mpr hE0))
  set s : ℝ := schattenNorm p E
  have hsH_eq : schattenNorm p H = s := heq.symm
  let N : ℕ := Fintype.card (n × ι)
  obtain ⟨u, v, hu_ortho, hv_ortho, huHv⟩ := exists_orthonormal_pinch_singular_pair H
  let a : Fin N → ℝ≥0 := fun i ↦ ⟨E.toEuclideanLin.singularValues i / s,
    div_nonneg (E.toEuclideanLin.singularValues_nonneg _) hsE_pos.le⟩
  let b : Fin N → ℝ≥0 := fun i ↦ ⟨H.toEuclideanLin.singularValues i / s,
    div_nonneg (H.toEuclideanLin.singularValues_nonneg _) hsE_pos.le⟩
  have ha_coe (i : Fin N) : (a i : ℝ) = E.toEuclideanLin.singularValues i / s := rfl
  have hb_coe (i : Fin N) : (b i : ℝ) = H.toEuclideanLin.singularValues i / s := rfl
  have ha_anti : Antitone a := fun _ _ hij ↦
    Subtype.mk_le_mk.mpr (div_le_div_of_nonneg_right
      (E.toEuclideanLin.singularValues_antitone hij) hsE_pos.le)
  have ha_sum : ∑ i : Fin N, a i ^ p = 1 := by
    rw [← NNReal.coe_inj]
    simp only [NNReal.coe_sum, NNReal.coe_rpow, NNReal.coe_one, ha_coe]
    have hs_pow : ∑ i : Fin N, (E.toEuclideanLin.singularValues i) ^ p = s ^ p := by
      have hnn : 0 ≤ ∑ i : Fin N, (E.toEuclideanLin.singularValues i) ^ p :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (E.toEuclideanLin.singularValues_nonneg i) p
      dsimp only [s]
      rw [schattenNorm_def]
      change ∑ i : Fin N, (E.toEuclideanLin.singularValues i) ^ p =
        ((∑ i : Fin N, (E.toEuclideanLin.singularValues i) ^ p) ^ (1 / p)) ^ p
      rw [← Real.rpow_mul hnn, one_div_mul_cancel hp0.ne', Real.rpow_one]
    simp_rw [Real.div_rpow (E.toEuclideanLin.singularValues_nonneg _) hsE_pos.le]
    rw [← Finset.sum_div, hs_pow, div_self (Real.rpow_pos_of_pos hsE_pos p).ne']
  have hb_sum : ∑ i : Fin N, b i ^ p = 1 := by
    rw [← NNReal.coe_inj]
    simp only [NNReal.coe_sum, NNReal.coe_rpow, NNReal.coe_one, hb_coe]
    have hs_pow : ∑ i : Fin N, (H.toEuclideanLin.singularValues i) ^ p = s ^ p := by
      have hnn : 0 ≤ ∑ i : Fin N, (H.toEuclideanLin.singularValues i) ^ p :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (H.toEuclideanLin.singularValues_nonneg i) p
      rw [← hsH_eq, schattenNorm_def]
      change ∑ i : Fin N, (H.toEuclideanLin.singularValues i) ^ p =
        ((∑ i : Fin N, (H.toEuclideanLin.singularValues i) ^ p) ^ (1 / p)) ^ p
      rw [← Real.rpow_mul hnn, one_div_mul_cancel hp0.ne', Real.rpow_one]
    simp_rw [Real.div_rpow (H.toEuclideanLin.singularValues_nonneg _) hsE_pos.le]
    rw [← Finset.sum_div, hs_pow, div_self (Real.rpow_pos_of_pos hsE_pos p).ne']
  let w : ℕ → ℝ := fun i ↦ if hi : i < N then (a ⟨i, hi⟩ : ℝ) ^ (p - 1) else 0
  have hw_anti : ∀ i, i + 1 < N → w (i + 1) ≤ w i := fun i hi1 ↦ by
    have hi : i < N := Nat.lt_of_succ_lt hi1
    simp only [w, hi, hi1, ↓reduceDIte]
    exact Real.rpow_le_rpow (a _).coe_nonneg (ha_anti (Fin.mk_le_mk.mpr (Nat.le_succ i)))
      (sub_nonneg.mpr hp.le)
  have hw_nonneg : 0 ≤ w (N - 1) := by
    by_cases h : N - 1 < N
    · simp only [w, h, ↓reduceDIte]
      exact Real.rpow_nonneg (a _).coe_nonneg _
    · simp only [w, h, ↓reduceDIte, le_rfl]
  have hkyfan := H.toEuclideanLin.sum_antitone_mul_re_inner_le_sum_mul_singularValues
    u v hu_ortho hv_ortho hw_anti hw_nonneg
  have hkyfan_ab : ∑ i : Fin N, a i ^ (p - 1) * a i ≤ ∑ i : Fin N, a i ^ (p - 1) * b i := by
    have hreal :
        ∑ i : Fin N, (a i : ℝ) ^ (p - 1) * (a i : ℝ) ≤
          ∑ i : Fin N, (a i : ℝ) ^ (p - 1) * (b i : ℝ) := by
      have h1 : (∑ i : Fin N, (a i : ℝ) ^ (p - 1) * (a i : ℝ)) =
          (∑ i : Fin N, w i * RCLike.re ⟪u i, H.toEuclideanLin (v i)⟫_𝕜) / s := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (i : ℕ) < N := i.isLt
        rw [huHv i, RCLike.ofReal_re]
        simp only [w, hi, ↓reduceDIte, ha_coe]
        ring
      have h2 : (∑ i : Fin N, (a i : ℝ) ^ (p - 1) * (b i : ℝ)) =
          (∑ i : Fin N, w i * H.toEuclideanLin.singularValues i) / s := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (i : ℕ) < N := i.isLt
        simp only [w, hi, ↓reduceDIte, ha_coe, hb_coe]
        ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_right hkyfan hsE_pos.le
    exact_mod_cast hreal
  have hpow_mul (x : ℝ≥0) : x ^ (p - 1) * x = x ^ p := by
    by_cases hx : x = 0
    · subst hx
      rw [mul_zero, NNReal.zero_rpow hp0.ne']
    · nth_rw 2 [← NNReal.rpow_one x]
      rw [← NNReal.rpow_add hx, sub_add_cancel]
  have h1_le : 1 ≤ ∑ i : Fin N, a i ^ (p - 1) * b i := by
    calc (1 : ℝ≥0) = ∑ i : Fin N, a i ^ p := ha_sum.symm
      _ = ∑ i : Fin N, a i ^ (p - 1) * a i :=
          Finset.sum_congr rfl fun i _ ↦ (hpow_mul (a i)).symm
      _ ≤ ∑ i : Fin N, a i ^ (p - 1) * b i := hkyfan_ab
  let p₀ : ℝ≥0 := ⟨p, hp0.le⟩
  let q₀ : ℝ≥0 := NNReal.conjExponent p₀
  have hpq₀ : p₀.HolderConjugate q₀ := .conjExponent (by exact_mod_cast hp)
  have hyoung (i : Fin N) :
      a i ^ (p - 1) * b i ≤ (a i ^ (p - 1)) ^ (q₀ : ℝ) / q₀ + b i ^ (p₀ : ℝ) / p₀ :=
    NNReal.young_inequality (a i ^ (p - 1)) (b i) hpq₀.symm
  have hpq_mul : (p - 1) * (q₀ : ℝ) = p := hpq₀.coe.sub_one_mul_conj
  have hyoung_simp (i : Fin N) : (a i ^ (p - 1)) ^ (q₀ : ℝ) = a i ^ p := by
    rw [← NNReal.rpow_mul, hpq_mul]
  have hsum_young :
      ∑ i : Fin N, ((a i ^ (p - 1)) ^ (q₀ : ℝ) / q₀ + b i ^ (p₀ : ℝ) / p₀) = 1 := by
    simp_rw [hyoung_simp]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ha_sum,
      show (∑ i : Fin N, b i ^ (p₀ : ℝ)) = 1 from hb_sum]
    simp only [one_div]
    rw [add_comm, hpq₀.inv_add_inv_eq_one]
  have hsum_eq :
      ∑ i : Fin N, a i ^ (p - 1) * b i =
        ∑ i : Fin N, ((a i ^ (p - 1)) ^ (q₀ : ℝ) / q₀ + b i ^ (p₀ : ℝ) / p₀) :=
    le_antisymm (Finset.sum_le_sum fun i _ ↦ hyoung i) (hsum_young ▸ h1_le)
  have hpt_eq := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hyoung i).mp hsum_eq
  have hsv_eq : ∀ i : Fin N,
      E.toEuclideanLin.singularValues i = H.toEuclideanLin.singularValues i := fun i ↦ by
    have hi_young := (NNReal.young_inequality_eq_iff (a i ^ (p - 1)) (b i) hpq₀.symm).mp
      (hpt_eq i (Finset.mem_univ i))
    rw [hyoung_simp i] at hi_young
    have hab_i : a i = b i := (NNReal.rpow_eq_rpow_iff hp0.ne').mp hi_young
    have hab_coe : (a i : ℝ) = (b i : ℝ) := congrArg NNReal.toReal hab_i
    rw [ha_coe, hb_coe] at hab_coe
    exact (div_left_inj₀ hsE_pos.ne').mp hab_coe
  have h2_eq : schattenNorm 2 E ^ 2 = schattenNorm 2 H ^ 2 := by
    rw [schattenNorm_two_sq, schattenNorm_two_sq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsv_eq i]
  have hpyth := schattenNorm_two_sq_eq_blockPinch_add_sub H
  have hdiff0 : schattenNorm 2 (H - E) = 0 := by
    have hsq0 : schattenNorm 2 (H - E) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  exact sub_eq_zero.mp ((schattenNorm_eq_zero_iff two_pos).mp hdiff0)

end BlockPinching

end Papers.arxiv_2609_39659

end
