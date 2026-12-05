module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi,
"The first fatal axiom for weakened sequential products on finite MV-effect algebras: Local
obstruction, exact low-rank classification, and the rank-one boundary case",
arXiv:2604.03324 (v1), https://arxiv.org/abs/2604.03324v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_03324.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Candidate-Space Classification on Finite MV-Effect Algebras

This module formalizes the general candidate-space theory of Section 5 of `arXiv:2604.03324v1`
(`finite_mv_sequential_article_novelty.tex`, lines 317–433); the homogeneous-power results
(Corollaries 5.6 and 5.8 and Remark 5.7, lines 435–483) live in
`Papers.arxiv_2604_03324.HomogeneousPowers`:

1. $(\mathbf{u}, \mathbf{v})$-subunital matrices (`IsSubunitalMatrix`, `IsEndoSubunitalMatrix`,
   `SubunitalMatrix`, `SubunitalEndo`) and their induced additive maps (`subunitalMap`).
2. **Matrix classification of additive maps**: additive maps
   $E_{\mathbf{u}} \to E_{\mathbf{v}}$ correspond bijectively to
   $(\mathbf{u}, \mathbf{v})$-subunital matrices $M \in M_{s \times r}(\mathbb{N})$ via
   $L(x) = M x$, and equivalently to restrictions of positive group homomorphisms
   $\mathbb{Z}^r \to \mathbb{Z}^s$ sending $\mathbf{u}$ below $\mathbf{v}$.
3. **Rank-one zero/identity dichotomy**: additive self-maps of
   $E_{(n)}$ and $C_n$ ($n \ge 1$) are exclusively `0` and `id`.
4. **`(S1)`+`(S2)` classification and counting**: `(S1)`+`(S2)` operations on $E \cong
E_{\mathbf{u}}$ correspond
   to arbitrary $\mathbf{u}$-subunital rows $M_a$ for $a \neq \mathbf{u}$ with
   $M_{\mathbf{u}} = I_r$, yielding $\#\mathcal{M}(\mathbf{u}) = \prod_{i=1}^r
   \#\{\alpha \in \mathbb{N}^r : \alpha \cdot \mathbf{u} \le u_i\}$ and
   $\#\mathcal{M}(\mathbf{u})^{|E_{\mathbf{u}}| - 1}$ `(S1)`+`(S2)` operations.

## Main declarations

- `Papers.arxiv_2604_03324.IsSubunitalMatrix`, `Papers.arxiv_2604_03324.IsEndoSubunitalMatrix`,
  `Papers.arxiv_2604_03324.SubunitalMatrix`, `Papers.arxiv_2604_03324.SubunitalEndo`,
  `Papers.arxiv_2604_03324.subunitalMap`.
- `Papers.arxiv_2604_03324.isEffectAdditive_iff_existsUnique_subunitalMatrix`,
  `Papers.arxiv_2604_03324.additiveMapSubunitalMatrixEquiv`,
  `Papers.arxiv_2604_03324.isEffectAdditive_iff_posAddMonoidHom_int`: Theorem 5.2.
- `Papers.arxiv_2604_03324.isEffectAdditive_simplicialInterval_singleton_iff`,
  `Papers.arxiv_2604_03324.isEffectAdditive_chain_iff`:
  Remark 5.3.
- `Papers.arxiv_2604_03324.isS12_simplicialInterval_iff`,
  `Papers.arxiv_2604_03324.isS12_iff_existsUnique_subunitalMatrix`,
  `Papers.arxiv_2604_03324.s12EquivSubunitalEndo`: Corollary 5.4.
- `Papers.arxiv_2604_03324.card_subunitalEndo`,
  `Papers.arxiv_2604_03324.card_s12_simplicialInterval`: Corollary 5.5.

## Source correspondence

- `finite_mv_sequential_article_novelty.tex:320–322`: `IsSubunitalMatrix`, `IsEndoSubunitalMatrix`.
- `\label{thm:additive-maps-matrix}` (`finite_mv_sequential_article_novelty.tex:324–338`):
  `isEffectAdditive_iff_existsUnique_subunitalMatrix`, `additiveMapSubunitalMatrixEquiv`,
  `isEffectAdditive_iff_posAddMonoidHom_int`.
- `\label{rem:rank-one-special}` (`finite_mv_sequential_article_novelty.tex:380–382`):
  `isEffectAdditive_simplicialInterval_singleton_iff`, `isEffectAdditive_chain_iff`.
- `\label{cor:S1S2-classification-mv}` (`finite_mv_sequential_article_novelty.tex:384–395`):
  `isS12_simplicialInterval_iff`, `isS12_iff_existsUnique_subunitalMatrix`,
  `s12EquivSubunitalEndo`.
- `\label{cor:counting-general}` (`finite_mv_sequential_article_novelty.tex:411–425`):
  `card_subunitalEndo`, `card_s12_simplicialInterval`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03324

open PaperLib
open EffectAlgebra
open scoped Matrix

/-! ### 1. $(\mathbf{u}, \mathbf{v})$-Subunital Matrices and Matrix Classification (Theorem 5.2) -/

section SubunitalMatrices

/-- **Definition 5.1** (`finite_mv_sequential_article_novelty.tex:320–322`): a matrix
$M \in M_{s \times r}(\mathbb{N})$ is $(\mathbf{u}, \mathbf{v})$-subunital if
$M \mathbf{u} \le \mathbf{v}$ coordinatewise. -/
def IsSubunitalMatrix {r s : ℕ} (u : Fin r → ℕ) (v : Fin s → ℕ)
    (M : Matrix (Fin s) (Fin r) ℕ) : Prop :=
  M *ᵥ u ≤ v

/-- Coordinatewise characterization of `IsSubunitalMatrix`. -/
theorem isSubunitalMatrix_iff {r s : ℕ} {u : Fin r → ℕ} {v : Fin s → ℕ}
    {M : Matrix (Fin s) (Fin r) ℕ} :
    IsSubunitalMatrix u v M ↔ ∀ i : Fin s, (M *ᵥ u) i ≤ v i := by
  rfl

/-- Special case $\mathbf{u} = \mathbf{v}$: $M \in M_r(\mathbb{N})$ is $\mathbf{u}$-subunital if
$M \mathbf{u} \le \mathbf{u}$ coordinatewise. -/
abbrev IsEndoSubunitalMatrix {r : ℕ} (u : Fin r → ℕ) (M : Matrix (Fin r) (Fin r) ℕ) : Prop :=
  IsSubunitalMatrix u u M

/-- Unfolding of `IsEndoSubunitalMatrix`. -/
theorem isEndoSubunitalMatrix_iff {r : ℕ} {u : Fin r → ℕ} {M : Matrix (Fin r) (Fin r) ℕ} :
    IsEndoSubunitalMatrix u M ↔ ∀ i : Fin r, (M *ᵥ u) i ≤ u i := by
  rfl

/-- The type of $(\mathbf{u}, \mathbf{v})$-subunital matrices in $M_{s \times r}(\mathbb{N})$. -/
abbrev SubunitalMatrix {r s : ℕ} (u : Fin r → ℕ) (v : Fin s → ℕ) : Type :=
  {M : Matrix (Fin s) (Fin r) ℕ // IsSubunitalMatrix u v M}

/-- The type $\mathcal{M}(\mathbf{u}) := \{M \in M_r(\mathbb{N}) : M \mathbf{u} \le \mathbf{u}\}$
of $\mathbf{u}$-subunital matrices. -/
abbrev SubunitalEndo {r : ℕ} (u : Fin r → ℕ) : Type :=
  {M : Matrix (Fin r) (Fin r) ℕ // IsEndoSubunitalMatrix u M}

/-- The zero matrix is $(\mathbf{u}, \mathbf{v})$-subunital. -/
theorem isSubunitalMatrix_zero {r s : ℕ} (u : Fin r → ℕ) (v : Fin s → ℕ) :
    IsSubunitalMatrix u v 0 := by
  intro i
  simp

/-- The identity matrix $I_r$ is $\mathbf{u}$-subunital. -/
theorem isEndoSubunitalMatrix_one {r : ℕ} (u : Fin r → ℕ) :
    IsEndoSubunitalMatrix u 1 := by
  intro i
  change (Matrix.diagonal (fun _ : Fin r ↦ (1 : ℕ)) *ᵥ u) i ≤ u i
  rw [Matrix.mulVec_diagonal, one_mul]

/-- The map $E_{\mathbf{u}} \to E_{\mathbf{v}}$ sending $x \mapsto M x$ induced by a
$(\mathbf{u}, \mathbf{v})$-subunital matrix $M$. -/
def subunitalMap {r s : ℕ} {u : Fin r → ℕ} {v : Fin s → ℕ}
    (M : Matrix (Fin s) (Fin r) ℕ) (hM : IsSubunitalMatrix u v M)
    (x : SimplicialInterval u) : SimplicialInterval v where
  toFun := M *ᵥ x
  le_bound i :=
    calc ∑ j : Fin r, M i j * x j
        ≤ ∑ j : Fin r, M i j * u j :=
          Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left (M i j) (x.apply_le_bound j)
      _ ≤ v i := hM i

@[simp]
theorem subunitalMap_apply {r s : ℕ} {u : Fin r → ℕ} {v : Fin s → ℕ}
    (M : Matrix (Fin s) (Fin r) ℕ) (hM : IsSubunitalMatrix u v M)
    (x : SimplicialInterval u) (i : Fin s) :
    subunitalMap M hM x i = (M *ᵥ x) i := by
  rfl

/-- Every $(\mathbf{u}, \mathbf{v})$-subunital matrix induces an additive map
$E_{\mathbf{u}} \to E_{\mathbf{v}}$ (`finite_mv_sequential_article_novelty.tex:369–377`). -/
theorem isEffectAdditive_subunitalMap {r s : ℕ} {u : Fin r → ℕ} {v : Fin s → ℕ}
    (M : Matrix (Fin s) (Fin r) ℕ) (hM : IsSubunitalMatrix u v M) :
    IsEffectAdditive (subunitalMap M hM) := by
  rw [isEffectAdditive_def]
  intro x y z hxyz
  rw [SimplicialInterval.padd_eq_some_iff] at hxyz ⊢
  intro i
  have hxy : (x : Fin r → ℕ) + (y : Fin r → ℕ) = (z : Fin r → ℕ) := funext hxyz
  simp only [subunitalMap_apply, ← Pi.add_apply, ← Matrix.mulVec_add, hxy]

/-- Matrix whose $j$th column is $L(e_j)$ for a map $L : E_{\mathbf{u}} \to E_{\mathbf{v}}$. -/
def additiveMatrix {r s : ℕ} {u : Fin r → ℕ} {v : Fin s → ℕ} (hu : ∀ j : Fin r, 0 < u j)
    (L : SimplicialInterval u → SimplicialInterval v) : Matrix (Fin s) (Fin r) ℕ :=
  Matrix.of fun i j ↦ L (basisVec u hu j) i

@[simp]
theorem additiveMatrix_apply {r s : ℕ} {u : Fin r → ℕ} {v : Fin s → ℕ}
    (hu : ∀ j : Fin r, 0 < u j) (L : SimplicialInterval u → SimplicialInterval v)
    (i : Fin s) (j : Fin r) :
    additiveMatrix hu L i j = L (basisVec u hu j) i := by
  rfl

private lemma mulVec_basisVec {r s : ℕ} {u : Fin r → ℕ} (hu : ∀ j : Fin r, 0 < u j)
    (M : Matrix (Fin s) (Fin r) ℕ) (i : Fin s) (j : Fin r) :
    (M *ᵥ basisVec u hu j) i = M i j := by
  have hcoe : (basisVec u hu j : Fin r → ℕ) = Pi.single j 1 := funext (basisVec_apply u hu j)
  rw [hcoe]
  exact dotProduct_single_one (M.row i) j

private def singleCoord {r : ℕ} (u : Fin r → ℕ) (j : Fin r) (k : ℕ) (hk : k ≤ u j) :
    SimplicialInterval u where
  toFun := Pi.single j k
  le_bound l := by
    by_cases hlj : l = j
    · subst hlj; simpa using hk
    · simp [hlj]

private def truncVec {r : ℕ} {u : Fin r → ℕ} (x : SimplicialInterval u) (m : ℕ) :
    SimplicialInterval u where
  toFun j := if j.1 < m then x j else 0
  le_bound j := by
    split_ifs
    · exact x.apply_le_bound j
    · exact Nat.zero_le _

private lemma additive_apply_eq_mulVec {r s : ℕ} {u : Fin r → ℕ} {v : Fin s → ℕ}
    (hu : ∀ j : Fin r, 0 < u j) {L : SimplicialInterval u → SimplicialInterval v}
    (hL : IsEffectAdditive L) (x : SimplicialInterval u) (i : Fin s) :
    L x i = (additiveMatrix hu L *ᵥ x) i := by
  have hsingle : ∀ (j : Fin r) (k : ℕ) (hk : k ≤ u j),
      L (singleCoord u j k hk) i = additiveMatrix hu L i j * k := by
    intro j k hk
    have hnsmul : paddNSMul k (basisVec u hu j) = some (singleCoord u j k hk) := by
      rw [SimplicialInterval.paddNSMul_eq_some_iff]
      intro l
      by_cases hlj : l = j
      · subst hlj; simp [singleCoord]
      · simp [singleCoord, hlj]
    have hL_nsmul := hL.map_paddNSMul hnsmul
    have hi := (SimplicialInterval.paddNSMul_eq_some_iff.mp hL_nsmul) i
    rw [additiveMatrix_apply, Nat.mul_comm]
    exact hi.symm
  have htrunc : ∀ m : ℕ, m ≤ r →
      L (truncVec x m) i =
        ∑ j : Fin r, if j.1 < m then additiveMatrix hu L i j * x j else 0 := by
    intro m hm
    induction m with
    | zero =>
      have h0 : truncVec x 0 = 0 := by
        ext j; simp [truncVec]
      rw [h0, hL.map_zero]
      simp
    | succ m ih =>
      have hm_lt : m < r := Nat.lt_of_succ_le hm
      let j₀ : Fin r := ⟨m, hm_lt⟩
      have hpadd : padd (truncVec x m) (singleCoord u j₀ (x j₀) (x.apply_le_bound j₀)) =
          some (truncVec x (m + 1)) := by
        rw [SimplicialInterval.padd_eq_some_iff]
        intro j
        simp only [truncVec, singleCoord, SimplicialInterval.coe_mk]
        rcases lt_trichotomy j.1 m with hlt | heq | hgt
        · have hjne : j ≠ j₀ := fun h ↦ by subst h; exact lt_irrefl m hlt
          have hlt' : j.1 < m + 1 := by omega
          simp [hlt, hlt', hjne]
        · have hjeq : j = j₀ := Fin.ext heq
          subst hjeq
          simp [j₀]
        · have hjne : j ≠ j₀ := fun h ↦ by subst h; exact lt_irrefl m hgt
          have hnot1 : ¬ j.1 < m := by omega
          have hnot2 : ¬ j.1 < m + 1 := by omega
          simp [hnot1, hnot2, hjne]
      have hLpadd :=
        (SimplicialInterval.padd_eq_some_iff.mp ((isEffectAdditive_def L).mp hL hpadd) i).symm
      rw [hLpadd, ih (Nat.le_of_lt hm_lt), hsingle j₀ (x j₀) (x.apply_le_bound j₀)]
      have hpoint : ∀ j : Fin r,
          (if j.1 < m + 1 then additiveMatrix hu L i j * x j else 0) =
            (if j.1 < m then additiveMatrix hu L i j * x j else 0) +
              (if j = j₀ then additiveMatrix hu L i j * x j else 0) := by
        intro j
        rcases lt_trichotomy j.1 m with hlt | heq | hgt
        · have hjne : j ≠ j₀ := fun h ↦ by subst h; exact lt_irrefl m hlt
          have hlt' : j.1 < m + 1 := by omega
          simp [hlt, hlt', hjne]
        · have hjeq : j = j₀ := Fin.ext heq
          subst hjeq
          simp [j₀]
        · have hjne : j ≠ j₀ := fun h ↦ by subst h; exact lt_irrefl m hgt
          have hnot1 : ¬ j.1 < m := by omega
          have hnot2 : ¬ j.1 < m + 1 := by omega
          simp [hnot1, hnot2, hjne]
      simp_rw [hpoint, Finset.sum_add_distrib]
      simp
  have hx_eq : truncVec x r = x := by
    ext j; simp [truncVec]
  have hfinal := htrunc r le_rfl
  rw [hx_eq] at hfinal
  have hsum : (∑ j : Fin r, if j.1 < r then additiveMatrix hu L i j * x j else 0) =
      ∑ j : Fin r, additiveMatrix hu L i j * x j :=
    Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hsum] at hfinal
  exact hfinal

private lemma isSubunital_additiveMatrix {r s : ℕ} {u : Fin r → ℕ} {v : Fin s → ℕ}
    (hu : ∀ j : Fin r, 0 < u j) {L : SimplicialInterval u → SimplicialInterval v}
    (hL : IsEffectAdditive L) : IsSubunitalMatrix u v (additiveMatrix hu L) := by
  intro i
  have h1 : (additiveMatrix hu L *ᵥ u) i =
      (additiveMatrix hu L *ᵥ (1 : SimplicialInterval u)) i := rfl
  rw [h1, ← additive_apply_eq_mulVec hu hL 1 i]
  exact (L 1).apply_le_bound i

/-- **Theorem 5.2 (Matrix classification of additive maps)** (`\label{thm:additive-maps-matrix}`,
`finite_mv_sequential_article_novelty.tex:324–336`): for $\mathbf{u} \in \mathbb{N}_{>0}^r$, a map
$L : E_{\mathbf{u}} \to E_{\mathbf{v}}$ is additive if and only if there exists a unique
$(\mathbf{u}, \mathbf{v})$-subunital matrix $M \in M_{s \times r}(\mathbb{N})$ such that
$L(x) = M x$ for all $x \in E_{\mathbf{u}}$. -/
theorem isEffectAdditive_iff_existsUnique_subunitalMatrix {r s : ℕ} {u : Fin r → ℕ}
    {v : Fin s → ℕ} (hu : ∀ j : Fin r, 0 < u j)
    {L : SimplicialInterval u → SimplicialInterval v} :
    IsEffectAdditive L ↔
      ∃! M : Matrix (Fin s) (Fin r) ℕ,
        IsSubunitalMatrix u v M ∧
          ∀ (x : SimplicialInterval u) (i : Fin s), L x i = (M *ᵥ x) i := by
  constructor
  · intro hL
    refine ⟨additiveMatrix hu L,
      ⟨isSubunital_additiveMatrix hu hL, additive_apply_eq_mulVec hu hL⟩, fun M ⟨_, hMact⟩ ↦ ?_⟩
    ext i j
    rw [additiveMatrix_apply, hMact (basisVec u hu j) i, mulVec_basisVec hu M i j]
  · rintro ⟨M, ⟨hMsub, hMact⟩, _⟩
    have hL_eq : L = subunitalMap M hMsub := by
      funext x
      ext i
      exact hMact x i
    rw [hL_eq]
    exact isEffectAdditive_subunitalMap M hMsub

/-- Bijection between additive maps $E_{\mathbf{u}} \to E_{\mathbf{v}}$ and
$(\mathbf{u}, \mathbf{v})$-subunital matrices. -/
def additiveMapSubunitalMatrixEquiv {r s : ℕ} {u : Fin r → ℕ} (hu : ∀ j : Fin r, 0 < u j)
    (v : Fin s → ℕ) :
    {L : SimplicialInterval u → SimplicialInterval v // IsEffectAdditive L} ≃
      SubunitalMatrix u v where
  toFun L := ⟨additiveMatrix hu L.1, isSubunital_additiveMatrix hu L.2⟩
  invFun M := ⟨subunitalMap M.1 M.2, isEffectAdditive_subunitalMap M.1 M.2⟩
  left_inv L := by
    apply Subtype.ext; funext x; ext i
    exact (additive_apply_eq_mulVec hu L.2 x i).symm
  right_inv M := by
    apply Subtype.ext; ext i j
    dsimp only
    rw [additiveMatrix_apply, subunitalMap_apply, mulVec_basisVec hu M.1 i j]

/-- **Theorem 5.2 (Positive group homomorphism formulation)** (`\label{thm:additive-maps-matrix}`,
`finite_mv_sequential_article_novelty.tex:337`): for $\mathbf{u} \in \mathbb{N}_{>0}^r$, the
additive maps $E_{\mathbf{u}} \to E_{\mathbf{v}}$ are precisely the restrictions to
$E_{\mathbf{u}}$ of positive group homomorphisms $\mathbb{Z}^r \to \mathbb{Z}^s$ sending
$\mathbf{u}$ below $\mathbf{v}$. -/
theorem isEffectAdditive_iff_posAddMonoidHom_int {r s : ℕ} {u : Fin r → ℕ} {v : Fin s → ℕ}
    (hu : ∀ j : Fin r, 0 < u j) {L : SimplicialInterval u → SimplicialInterval v} :
    IsEffectAdditive L ↔
      ∃ φ : (Fin r → ℤ) →+ (Fin s → ℤ),
        (∀ z : Fin r → ℤ, 0 ≤ z → 0 ≤ φ z) ∧
        φ (fun j ↦ (u j : ℤ)) ≤ (fun i ↦ (v i : ℤ)) ∧
        ∀ (x : SimplicialInterval u) (i : Fin s),
          (L x i : ℤ) = φ (fun j ↦ (x j : ℤ)) i := by
  constructor
  · intro hL
    obtain ⟨M, ⟨hMsub, hMact⟩, _⟩ :=
      (isEffectAdditive_iff_existsUnique_subunitalMatrix hu).mp hL
    let φ : (Fin r → ℤ) →+ (Fin s → ℤ) :=
      { toFun := fun z i ↦ ∑ j : Fin r, (M i j : ℤ) * z j
        map_zero' := by funext i; simp
        map_add' := fun z₁ z₂ ↦ by
          funext i
          simp [mul_add, Finset.sum_add_distrib] }
    refine ⟨φ, ?_, ?_, ?_⟩
    · intro z hz i
      change 0 ≤ ∑ j : Fin r, (M i j : ℤ) * z j
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Int.natCast_nonneg _) (hz j)
    · intro i
      have hi : ∑ j : Fin r, M i j * u j ≤ v i := hMsub i
      have hcast : (∑ j : Fin r, (M i j : ℤ) * (u j : ℤ)) =
          ((∑ j : Fin r, M i j * u j : ℕ) : ℤ) := by
        push_cast; rfl
      change ∑ j : Fin r, (M i j : ℤ) * (u j : ℤ) ≤ (v i : ℤ)
      rw [hcast]
      exact Int.ofNat_le.mpr hi
    · intro x i
      rw [hMact x i, Matrix.mulVec_apply_eq_sum]
      push_cast
      rfl
  · rintro ⟨φ, _, _, hφ_eq⟩
    rw [isEffectAdditive_def]
    intro x y w hxyw
    rw [SimplicialInterval.padd_eq_some_iff] at hxyw ⊢
    intro i
    have hw_int : (fun j : Fin r ↦ (w j : ℤ)) =
        (fun j ↦ (x j : ℤ)) + (fun j ↦ (y j : ℤ)) := by
      funext j
      rw [Pi.add_apply, ← hxyw j]
      push_cast; rfl
    have hLw := hφ_eq w i
    rw [hw_int, map_add, Pi.add_apply, ← hφ_eq x i, ← hφ_eq y i] at hLw
    exact Int.ofNat.inj hLw.symm

end SubunitalMatrices

/-! ### 2. Rank-One Zero/Identity Dichotomy (Remark 5.3) -/

section RankOneDichotomy

/-- **Remark 5.3 (matrix form)** (`\label{rem:rank-one-special}`,
`finite_mv_sequential_article_novelty.tex:380–382`): for $n \ge 1$, a $1 \times 1$ matrix $[m]$ is
$(n)$-subunital iff $m \in \{0, 1\}$. -/
theorem isEndoSubunitalMatrix_singleton_iff {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin 1) (Fin 1) ℕ} :
    IsEndoSubunitalMatrix ![n] M ↔ M 0 0 = 0 ∨ M 0 0 = 1 := by
  rw [isEndoSubunitalMatrix_iff]
  constructor
  · intro h
    have h0 := h 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero] at h0
    have hm1 : M 0 0 ≤ 1 := by
      by_contra hgt
      have h2 : 2 * n ≤ M 0 0 * n := Nat.mul_le_mul_right n (by omega)
      omega
    omega
  · intro hm i
    rw [Fin.eq_zero i]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
    rcases hm with h0 | h1
    · simp [h0]
    · simp [h1]

/-- **Remark 5.3 (on $E_{(n)}$)**: for $n \ge 1$, the additive
self-maps of $E_{(n)}$ are exclusively `0` and `id`. -/
theorem isEffectAdditive_simplicialInterval_singleton_iff {n : ℕ} (hn : 0 < n)
    {L : SimplicialInterval ![n] → SimplicialInterval ![n]} :
    IsEffectAdditive L ↔ L = 0 ∨ L = id := by
  have hu : ∀ j : Fin 1, 0 < (![n] : Fin 1 → ℕ) j := fun j ↦ by
    rw [Fin.eq_zero j]; simpa using hn
  constructor
  · intro hL
    obtain ⟨M, ⟨hMsub, hMact⟩, _⟩ :=
      (isEffectAdditive_iff_existsUnique_subunitalMatrix hu).mp hL
    rcases (isEndoSubunitalMatrix_singleton_iff hn).mp hMsub with h0 | h1
    · left
      funext x; ext i; rw [Fin.eq_zero i, hMact x 0]
      simp [Matrix.mulVec, dotProduct, h0]
    · right
      funext x; ext i; rw [Fin.eq_zero i, hMact x 0]
      simp [Matrix.mulVec, dotProduct, h1]
  · rintro (rfl | rfl)
    · rw [isEffectAdditive_def]
      intro x y z _
      change padd (0 : SimplicialInterval ![n]) 0 = some 0
      exact padd_zero 0
    · rw [isEffectAdditive_def]
      intro x y z hxyz
      exact hxyz

/-- **Remark 5.3 (on `Chain n`)**: for $n \ge 1$, the additive
self-maps of `Chain n` are exclusively `0` and `id`. -/
theorem isEffectAdditive_chain_iff {n : ℕ} (hn : 0 < n) {L : Chain n → Chain n} :
    IsEffectAdditive L ↔ L = 0 ∨ L = id := by
  let e := simplicialIntervalSingletonIso n
  let L' : SimplicialInterval ![n] → SimplicialInterval ![n] := fun x ↦ e.symm (L (e x))
  have hiff : IsEffectAdditive L ↔ IsEffectAdditive L' := by
    rw [isEffectAdditive_def, isEffectAdditive_def]
    constructor
    · intro hL x y z hxyz
      have he : padd (e x) (e y) = some (e z) := e.toHom.map_padd hxyz
      simpa [L'] using e.symm.toHom.map_padd (hL he)
    · intro hL' x y z hxyz
      have he : padd (e.symm x) (e.symm y) = some (e.symm z) := e.symm.toHom.map_padd hxyz
      simpa [L'] using e.toHom.map_padd (hL' he)
  rw [hiff, isEffectAdditive_simplicialInterval_singleton_iff hn]
  constructor
  · rintro (h0 | hid)
    · left
      funext c
      have hc := congrFun h0 (e.symm c)
      simpa [L'] using congrArg e hc
    · right
      funext c
      have hc := congrFun hid (e.symm c)
      simpa [L'] using congrArg e hc
  · rintro (rfl | rfl)
    · left; funext x; change e.symm 0 = 0; exact e.symm.map_zero
    · right; funext x; simp [L']

end RankOneDichotomy

/-! ### 3. `(S1)`+`(S2)` Classification and General Counting (Corollaries 5.4 & 5.5) -/

section S1S2ClassificationAndCounting

/-- **Corollary 5.4 (on $E_{\mathbf{u}}$)** (`\label{cor:S1S2-classification-mv}`,
`finite_mv_sequential_article_novelty.tex:384–395`): for $\mathbf{u} \in \mathbb{N}_{>0}^r$, a
binary operation `op` on $E_{\mathbf{u}}$ satisfies `(S1)` and `(S2)` iff there exists a unique
family $a \mapsto M_a$ of $\mathbf{u}$-subunital matrices with $M_{\mathbf{u}} = I_r$ and
$a \circ x = M_a x$ for all $a, x \in E_{\mathbf{u}}$. -/
theorem isS12_simplicialInterval_iff {r : ℕ} {u : Fin r → ℕ} (hu : ∀ i : Fin r, 0 < u i)
    {op : SimplicialInterval u → SimplicialInterval u → SimplicialInterval u} :
    IsS12 op ↔
      ∃! M : SimplicialInterval u → Matrix (Fin r) (Fin r) ℕ,
        (∀ a : SimplicialInterval u, IsEndoSubunitalMatrix u (M a)) ∧
        M 1 = 1 ∧
        ∀ (a x : SimplicialInterval u) (i : Fin r), op a x i = (M a *ᵥ x) i := by
  rw [isS12_iff, isS1_iff, isS2_iff]
  constructor
  · rintro ⟨hS1, hS2⟩
    have hex : ∀ a : SimplicialInterval u,
        ∃! M : Matrix (Fin r) (Fin r) ℕ,
          IsEndoSubunitalMatrix u M ∧
            ∀ (x : SimplicialInterval u) (i : Fin r), op a x i = (M *ᵥ x) i :=
      fun a ↦ (isEffectAdditive_iff_existsUnique_subunitalMatrix hu).mp (hS1 a)
    refine ⟨fun a ↦ (hex a).choose, ⟨fun a ↦ (hex a).choose_spec.1.1, ?_,
        fun a ↦ (hex a).choose_spec.1.2⟩, fun M' ⟨hM'sub, _, hM'act⟩ ↦ ?_⟩
    · refine ((hex 1).choose_spec.2 1 ⟨isEndoSubunitalMatrix_one u, ?_⟩).symm
      intro x i
      rw [hS2 x]
      change x i = (Matrix.diagonal (fun _ : Fin r ↦ (1 : ℕ)) *ᵥ x) i
      rw [Matrix.mulVec_diagonal, one_mul]
    · funext a
      exact (hex a).choose_spec.2 (M' a) ⟨hM'sub a, hM'act a⟩
  · rintro ⟨M, ⟨hMsub, hM1, hMact⟩, _⟩
    refine ⟨fun a ↦ (isEffectAdditive_iff_existsUnique_subunitalMatrix hu).mpr ?_, fun x ↦ ?_⟩
    · refine ⟨M a, ⟨hMsub a, hMact a⟩, fun N ⟨_, hNact⟩ ↦ ?_⟩
      ext i j
      have h1 := hNact (basisVec u hu j) i
      have h2 := hMact a (basisVec u hu j) i
      rw [mulVec_basisVec hu N i j] at h1
      rw [mulVec_basisVec hu (M a) i j] at h2
      omega
    · ext i
      rw [hMact 1 x i, hM1]
      change (Matrix.diagonal (fun _ : Fin r ↦ (1 : ℕ)) *ᵥ x) i = x i
      rw [Matrix.mulVec_diagonal, one_mul]

/-- **Corollary 5.4 (isomorphism-transported form)**: for
any finite MV-effect algebra $E \cong E_{\mathbf{u}}$ ($\mathbf{u} \in \mathbb{N}_{>0}^r$), `(S1)`
and `(S2)` operations on $E$ correspond to unique $\mathbf{u}$-subunital matrix families $M_a$ with
$M_1 = I_r$. -/
theorem isS12_iff_existsUnique_subunitalMatrix {E : Type*} [EffectAlgebra E]
    {r : ℕ} {u : Fin r → ℕ} (hu : ∀ i : Fin r, 0 < u i)
    (e : EffectAlgIso E (SimplicialInterval u)) {op : E → E → E} :
    IsS12 op ↔
      ∃! M : E → Matrix (Fin r) (Fin r) ℕ,
        (∀ a : E, IsEndoSubunitalMatrix u (M a)) ∧
        M 1 = 1 ∧
        ∀ (a x : E) (i : Fin r), e (op a x) i = (M a *ᵥ e x) i := by
  rw [← isS12_conjOp_iff e, isS12_simplicialInterval_iff hu]
  constructor
  · rintro ⟨M, ⟨hsub, h1, hact⟩, huniq⟩
    refine ⟨fun a ↦ M (e a), ⟨fun a ↦ hsub (e a), ?_, fun a x i ↦ ?_⟩,
      fun M' ⟨hsub', h1', hact'⟩ ↦ ?_⟩
    · dsimp only; rw [e.map_one, h1]
    · simpa using hact (e a) (e x) i
    · have heq : (fun y ↦ M' (e.symm y)) = M := by
        refine huniq (fun y ↦ M' (e.symm y)) ⟨fun y ↦ hsub' (e.symm y), ?_, fun y z i ↦ ?_⟩
        · dsimp only; rw [e.symm.map_one, h1']
        · simpa using hact' (e.symm y) (e.symm z) i
      funext a
      have ha := congrFun heq (e a)
      simpa using ha
  · rintro ⟨M, ⟨hsub, h1, hact⟩, huniq⟩
    refine ⟨fun y ↦ M (e.symm y),
      ⟨fun y ↦ hsub (e.symm y), ?_, fun y z i ↦ ?_⟩,
      fun M' ⟨hsub', h1', hact'⟩ ↦ ?_⟩
    · dsimp only; rw [e.symm.map_one, h1]
    · simpa using hact (e.symm y) (e.symm z) i
    · have heq : (fun a ↦ M' (e a)) = M := by
        refine huniq (fun a ↦ M' (e a)) ⟨fun a ↦ hsub' (e a), ?_, fun a x i ↦ ?_⟩
        · dsimp only; rw [e.map_one, h1']
        · simpa using hact' (e a) (e x) i
      funext y
      have hy := congrFun heq (e.symm y)
      simpa using hy

/-- Explicit bijection between `(S1)`+`(S2)` operations on $E_{\mathbf{u}}$ and assignments
$\{a \in E_{\mathbf{u}} : a \neq \mathbf{u}\} \to \mathcal{M}(\mathbf{u})$
(`\label{cor:S1S2-classification-mv}`, line 394). -/
def s12EquivSubunitalEndo {r : ℕ} {u : Fin r → ℕ} (hu : ∀ i : Fin r, 0 < u i) :
    {op : SimplicialInterval u → SimplicialInterval u → SimplicialInterval u // IsS12 op} ≃
      ({a : SimplicialInterval u // a ≠ 1} → SubunitalEndo u) where
  toFun op a :=
    (additiveMapSubunitalMatrixEquiv hu u)
      ⟨op.1 a.1, (isS1_iff.mp (isS12_iff.mp op.2).1) a.1⟩
  invFun F :=
    ⟨fun a x ↦ if ha : a = 1 then x else subunitalMap (F ⟨a, ha⟩).1 (F ⟨a, ha⟩).2 x,
     isS12_iff.mpr
       ⟨isS1_iff.mpr fun a ↦ by
          by_cases ha : a = 1
          · subst ha
            rw [isEffectAdditive_def]
            intro x y z h
            simpa using h
          · simpa [ha] using isEffectAdditive_subunitalMap (F ⟨a, ha⟩).1 (F ⟨a, ha⟩).2,
        isS2_iff.mpr fun x ↦ by simp⟩⟩
  left_inv op := by
    apply Subtype.ext; funext a x
    by_cases ha : a = 1
    · subst ha
      simp [isS2_iff.mp (isS12_iff.mp op.2).2 x]
    · simp only [ha, ↓reduceDIte]
      have hL := (additiveMapSubunitalMatrixEquiv hu u).left_inv
        ⟨op.1 a, (isS1_iff.mp (isS12_iff.mp op.2).1) a⟩
      exact congrFun (congrArg Subtype.val hL) x
  right_inv F := by
    funext ⟨a, ha⟩
    apply Subtype.ext; ext i j
    change additiveMatrix hu
      (fun x ↦ if ha' : a = 1 then x else subunitalMap (F ⟨a, ha'⟩).1 (F ⟨a, ha'⟩).2 x) i j =
      (F ⟨a, ha⟩).1 i j
    rw [additiveMatrix_apply]
    simp only [ha, ↓reduceDIte, subunitalMap_apply, mulVec_basisVec hu (F ⟨a, ha⟩).1 i j]

/-- Row-wise decomposition of $\mathcal{M}(\mathbf{u})$. -/
def subunitalEndoRowEquiv {r : ℕ} (u : Fin r → ℕ) :
    SubunitalEndo u ≃ ∀ i : Fin r, {α : Fin r → ℕ // α ⬝ᵥ u ≤ u i} where
  toFun M i := ⟨M.1 i, M.2 i⟩
  invFun rows := ⟨Matrix.of fun i j ↦ (rows i).1 j, fun i ↦ (rows i).2⟩
  left_inv _ := Subtype.ext <| Matrix.ext fun _ _ ↦ rfl
  right_inv _ := funext fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl

/-- Finiteness of each subunital row set
$\{\alpha \in \mathbb{N}^r : \alpha \cdot \mathbf{u} \le b\}$ when
$\mathbf{u} \in \mathbb{N}_{>0}^r$. -/
theorem finite_subunitalRow {r : ℕ} {u : Fin r → ℕ} (hu : ∀ j : Fin r, 0 < u j) (b : ℕ) :
    Finite {α : Fin r → ℕ // α ⬝ᵥ u ≤ b} := by
  refine Finite.of_injective
    (fun α : {α : Fin r → ℕ // α ⬝ᵥ u ≤ b} ↦ fun j : Fin r ↦
      (⟨α.1 j, ?_⟩ : Fin (b + 1))) ?_
  · have hj_le : α.1 j * u j ≤ α.1 ⬝ᵥ u :=
      Finset.single_le_sum (fun k _ ↦ Nat.zero_le (α.1 k * u k)) (Finset.mem_univ j)
    have h1 : α.1 j * 1 ≤ α.1 j * u j := Nat.mul_le_mul_left (α.1 j) (hu j)
    have htot := α.2
    omega
  · intro α₁ α₂ heq
    apply Subtype.ext; funext j
    exact congrArg Fin.val (congrFun heq j)

/-- Finiteness of $\mathcal{M}(\mathbf{u})$ when $\mathbf{u} \in \mathbb{N}_{>0}^r$. -/
theorem finite_subunitalEndo {r : ℕ} {u : Fin r → ℕ} (hu : ∀ j : Fin r, 0 < u j) :
    Finite (SubunitalEndo u) := by
  have : ∀ i : Fin r, Finite {α : Fin r → ℕ // α ⬝ᵥ u ≤ u i} :=
    fun i ↦ finite_subunitalRow hu (u i)
  exact Finite.of_equiv _ (subunitalEndoRowEquiv u).symm

/-- **Corollary 5.5 (matrix count)** (`\label{cor:counting-general}`,
`finite_mv_sequential_article_novelty.tex:417–419`):
$\#\mathcal{M}(\mathbf{u}) = \prod_{i=1}^r \#\{\alpha \in \mathbb{N}^r :
\alpha \cdot \mathbf{u} \le u_i\}$. -/
theorem card_subunitalEndo {r : ℕ} (u : Fin r → ℕ) :
    Nat.card (SubunitalEndo u) =
      ∏ i : Fin r, Nat.card {α : Fin r → ℕ // α ⬝ᵥ u ≤ u i} := by
  rw [Nat.card_congr (subunitalEndoRowEquiv u), Nat.card_pi]

/-- **Corollary 5.5 (`(S1)`+`(S2)` operation count)** (`\label{cor:counting-general}`,
`finite_mv_sequential_article_novelty.tex:420–425`): for $\mathbf{u} \in \mathbb{N}_{>0}^r$, the
number of `(S1)`+`(S2)` operations on $E_{\mathbf{u}}$ is
$\#\mathcal{M}(\mathbf{u})^{|E_{\mathbf{u}}| - 1} =
\#\mathcal{M}(\mathbf{u})^{(\prod_{i=1}^r (u_i + 1)) - 1}$. -/
theorem card_s12_simplicialInterval {r : ℕ} {u : Fin r → ℕ} (hu : ∀ i : Fin r, 0 < u i) :
    Nat.card {op : SimplicialInterval u → SimplicialInterval u → SimplicialInterval u //
      IsS12 op} =
      Nat.card (SubunitalEndo u) ^ ((∏ i : Fin r, (u i + 1)) - 1) := by
  rw [Nat.card_congr (s12EquivSubunitalEndo hu), Nat.card_fun]
  congr 1
  rw [Nat.subtype_card (Finset.univ.erase (1 : SimplicialInterval u)) (by simp [and_comm]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    SimplicialInterval.card_simplicialInterval]

end S1S2ClassificationAndCounting

end Papers.arxiv_2604_03324
