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

public import Papers.arxiv_2604_03324.Classification

/-!
# Homogeneous Powers $C_n^r$: Coordinate Pickers and Non-Uniqueness

This module formalizes the homogeneous-power results of Section 5 of `arXiv:2604.03324v1`
(`finite_mv_sequential_article_novelty.tex`, lines 435–483):

1. **Coordinate-picker classification and counting** (`\label{cor:homogeneous-power}`,
   Corollary 5.6, lines 435–448): on the homogeneous power $E_{(n, \dots, n)} \cong C_n^r$
   ($n \ge 1$), additive self-maps are precisely the coordinate-picker maps `coordPicker φ`
   indexed by $\varphi : \mathrm{Fin}\, r \to \mathrm{Fin}\, (r + 1)$, yielding
   $\#\mathcal{M}((n, \dots, n)) = (r + 1)^r$ and `((r + 1)^r)^((n + 1)^r - 1)` `(S1)`+`(S2)`
   operations.
2. **Coordinate swap on $C_1^2$** (`finite_mv_sequential_article_novelty.tex:460–462`,
   Remark 5.7): on $C_1^2$, the coordinate swap $(x_1, x_2) \mapsto (x_2, x_1)$ is additive
   and distinct from both `0` and `id`.
3. **Permutation-twisted `(S1)`–`(S3)` operations $\tau_P$ and non-uniqueness**
   (`\label{cor:homogeneous-flexibility}`, Corollary 5.8, lines 464–477): every permutation
   matrix $P$ (`permMatrixOfPerm π`) is $(n, \dots, n)$-subunital and induces `permSimplicial π`,
   and the piecewise operation $\tau_P(0, x) = 0$, $\tau_P(\mathbf{u}, x) = x$,
   $\tau_P(a, x) = P x$ ($a \notin \{0, \mathbf{u}\}$) satisfies `(S1)`–`(S3)` on $C_n^r$ while
   differing from $\sigma_{C_n^r}$ whenever $r \ge 2$, $n \ge 1$, and $\pi \neq \mathrm{id}$.

## Main declarations

- `Papers.arxiv_2604_03324.coordPicker`, `Papers.arxiv_2604_03324.coordPicker_apply`,
  `Papers.arxiv_2604_03324.coordPickerMatrix`, `Papers.arxiv_2604_03324.coordPickerMatrixEquiv`,
  `Papers.arxiv_2604_03324.isEffectAdditive_homog_iff_coordPicker`,
  `Papers.arxiv_2604_03324.card_subunitalEndo_homog`,
  `Papers.arxiv_2604_03324.card_s12_homog`,
  `Papers.arxiv_2604_03324.card_s12_piChain`: Corollary 5.6.
- `Papers.arxiv_2604_03324.coordSwapC1Sq_additive`: Remark 5.7
  (`finite_mv_sequential_article_novelty.tex:460–462`).
- `Papers.arxiv_2604_03324.permSimplicial`, `Papers.arxiv_2604_03324.permSimplicial_apply`,
  `Papers.arxiv_2604_03324.isEffectAdditive_permSimplicial`,
  `Papers.arxiv_2604_03324.permMatrixOfPerm`,
  `Papers.arxiv_2604_03324.isEndoSubunitalMatrix_permMatrixOfPerm`,
  `Papers.arxiv_2604_03324.subunitalMap_permMatrixOfPerm`,
  `Papers.arxiv_2604_03324.tauPermOp`, `Papers.arxiv_2604_03324.isS123_tauPermOp`,
  `Papers.arxiv_2604_03324.tauPermOp_ne_sigmaOp`,
  `Papers.arxiv_2604_03324.exists_isS123_ne_sigmaOp_piChain`: Corollary 5.8.

## Source correspondence

- `\label{cor:homogeneous-power}` (`finite_mv_sequential_article_novelty.tex:435–448`):
  `coordPicker`, `coordPickerMatrix`, `coordPickerMatrixEquiv`,
  `isEffectAdditive_homog_iff_coordPicker`, `card_subunitalEndo_homog`, `card_s12_homog`,
  `card_s12_piChain`.
- `finite_mv_sequential_article_novelty.tex:460–462`: `coordSwapC1Sq_additive`.
- `\label{cor:homogeneous-flexibility}` (`finite_mv_sequential_article_novelty.tex:464–477`):
  `permSimplicial`, `isEffectAdditive_permSimplicial`, `permMatrixOfPerm`,
  `isEndoSubunitalMatrix_permMatrixOfPerm`, `subunitalMap_permMatrixOfPerm`, `tauPermOp`,
  `isS123_tauPermOp`, `tauPermOp_ne_sigmaOp`, `exists_isS123_ne_sigmaOp_piChain`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03324

open PaperLib
open EffectAlgebra
open scoped Matrix

/-! ### 1. Coordinate Pickers and Counting on Homogeneous Powers (Corollary 5.6 & Remark 5.7) -/

section CoordinatePickers

/-- Coordinate-picker map $L_\varphi : E_{(n,\dots,n)} \to E_{(n,\dots,n)}$ associated to
$\varphi : \mathrm{Fin}\, r \to \mathrm{Fin}\, (r + 1)$ (`\label{cor:homogeneous-power}`,
`finite_mv_sequential_article_novelty.tex:436–440`), sending coordinate $i$ to $0$ when
$\varphi(i) = 0$ and to $x_k$ when $\varphi(i) = k + 1$. -/
def coordPicker {r n : ℕ} (φ : Fin r → Fin (r + 1))
    (x : SimplicialInterval (Function.const (Fin r) n)) :
    SimplicialInterval (Function.const (Fin r) n) where
  toFun i := Fin.cases 0 (fun k : Fin r ↦ x k) (φ i)
  le_bound i := by
    refine Fin.cases ?_ ?_ (φ i)
    · exact Nat.zero_le n
    · intro k
      exact x.apply_le_bound k

@[simp]
theorem coordPicker_apply {r n : ℕ} (φ : Fin r → Fin (r + 1))
    (x : SimplicialInterval (Function.const (Fin r) n)) (i : Fin r) :
    coordPicker φ x i = Fin.cases 0 (fun k : Fin r ↦ x k) (φ i) := by
  rfl

/-- Subunital matrix realizing `coordPicker φ`. -/
def coordPickerMatrix {r : ℕ} (φ : Fin r → Fin (r + 1)) : Matrix (Fin r) (Fin r) ℕ :=
  Matrix.of fun i j ↦ Fin.cases 0 (fun k : Fin r ↦ (Pi.single k 1 : Fin r → ℕ) j) (φ i)

private lemma coordPickerMatrix_mulVec {r : ℕ} (φ : Fin r → Fin (r + 1)) (v : Fin r → ℕ)
    (i : Fin r) :
    (coordPickerMatrix φ *ᵥ v) i = Fin.cases 0 (fun k : Fin r ↦ v k) (φ i) := by
  change (fun j ↦ Fin.cases 0 (fun k : Fin r ↦ (Pi.single k 1 : Fin r → ℕ) j) (φ i)) ⬝ᵥ v = _
  refine Fin.cases ?_ ?_ (φ i)
  · simp
  · intro k
    simp

private lemma isEndoSubunital_coordPickerMatrix {r n : ℕ} (φ : Fin r → Fin (r + 1)) :
    IsEndoSubunitalMatrix (Function.const (Fin r) n) (coordPickerMatrix φ) := by
  rw [isEndoSubunitalMatrix_iff]
  intro i
  rw [coordPickerMatrix_mulVec]
  refine Fin.cases ?_ ?_ (φ i)
  · exact Nat.zero_le n
  · intro _
    exact le_rfl

private lemma row_sum_le_one_of_homog {r n : ℕ} (hn : 0 < n) {α : Fin r → ℕ}
    (h : α ⬝ᵥ Function.const (Fin r) n ≤ n) : ∑ j : Fin r, α j ≤ 1 := by
  have hsum : (∑ j : Fin r, α j) * n ≤ 1 * n := by
    rw [one_mul, Finset.sum_mul]
    exact h
  exact Nat.le_of_mul_le_mul_right hsum hn

private lemma eq_zero_or_single_of_sum_le_one {r : ℕ} {α : Fin r → ℕ}
    (h : ∑ j : Fin r, α j ≤ 1) :
    α = 0 ∨ ∃! k : Fin r, α = Pi.single k 1 := by
  by_cases hall : ∀ j : Fin r, α j = 0
  · exact Or.inl (funext hall)
  · right
    push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hα : α = Pi.single k 1 := by
      funext j
      by_cases hjk : j = k
      · subst hjk
        have hle : α j ≤ 1 := le_trans
          (Finset.single_le_sum (fun l _ ↦ Nat.zero_le (α l)) (Finset.mem_univ j)) h
        simp only [Pi.single_eq_same]
        omega
      · have hpair : α k + α j ≤ ∑ l : Fin r, α l := by
          have hsub : ({k, j} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg (f := α) hsub
            fun l _ _ ↦ Nat.zero_le (α l)
          rwa [Finset.sum_pair (Ne.symm hjk)] at hsum2
        simp only [Pi.single_eq_of_ne hjk]
        omega
    refine ⟨k, hα, fun k' hk' ↦ ?_⟩
    by_contra hne
    have h1 := congrFun (hα.symm.trans hk') k
    simp [Ne.symm hne] at h1

/-- Bijection between `(Fin r → Fin (r + 1))` and $\mathcal{M}((n, \dots, n))$ for $n \ge 1$. -/
noncomputable def coordPickerMatrixEquiv {r n : ℕ} (hn : 0 < n) :
    (Fin r → Fin (r + 1)) ≃ SubunitalEndo (Function.const (Fin r) n) := by
  classical
  refine Equiv.ofBijective
    (fun φ ↦ ⟨coordPickerMatrix φ, isEndoSubunital_coordPickerMatrix φ⟩) ⟨?_, ?_⟩
  · intro φ₁ φ₂ heq
    funext i
    have hrow : ∀ j : Fin r, coordPickerMatrix φ₁ i j = coordPickerMatrix φ₂ i j :=
      fun j ↦ congrArg (fun M : SubunitalEndo _ ↦ M.1 i j) heq
    cases h1 : φ₁ i using Fin.cases with
    | zero =>
      cases h2 : φ₂ i using Fin.cases with
      | zero => rfl
      | succ k₂ =>
        have hk := hrow k₂
        simp [coordPickerMatrix, h1, h2] at hk
    | succ k₁ =>
      cases h2 : φ₂ i using Fin.cases with
      | zero =>
        have hk := hrow k₁
        simp [coordPickerMatrix, h1, h2] at hk
      | succ k₂ =>
        by_cases hk : k₁ = k₂
        · subst hk; rfl
        · have hk' := hrow k₁
          simp [coordPickerMatrix, h1, h2, hk] at hk'
  · rintro ⟨M, hM⟩
    have hex : ∀ i : Fin r, ∃ c : Fin (r + 1), ∀ j : Fin r,
        M i j = Fin.cases 0 (fun k : Fin r ↦ (Pi.single k 1 : Fin r → ℕ) j) c := by
      intro i
      rcases eq_zero_or_single_of_sum_le_one
        (row_sum_le_one_of_homog hn (isEndoSubunitalMatrix_iff.mp hM i)) with
        hzero | ⟨k, hk, _⟩
      · exact ⟨0, fun j ↦ by simpa using congrFun hzero j⟩
      · exact ⟨k.succ, fun j ↦ by simpa using congrFun hk j⟩
    choose φ hφ using hex
    refine ⟨φ, Subtype.ext <| Matrix.ext fun i j ↦ (hφ i j).symm⟩

/-- **Corollary 5.6 (coordinate-picker classification)** (`\label{cor:homogeneous-power}`,
`finite_mv_sequential_article_novelty.tex:435–440`): for $\mathbf{u} = (n, \dots, n)$ with
$n \ge 1$, the additive self-maps of $E_{\mathbf{u}}$ are precisely the coordinate-picker maps
`coordPicker φ`. -/
theorem isEffectAdditive_homog_iff_coordPicker {r n : ℕ} (hn : 0 < n)
    {L : SimplicialInterval (Function.const (Fin r) n) →
      SimplicialInterval (Function.const (Fin r) n)} :
    IsEffectAdditive L ↔ ∃! φ : Fin r → Fin (r + 1), L = coordPicker φ := by
  have hu : ∀ j : Fin r, 0 < Function.const (Fin r) n j := fun _ ↦ hn
  constructor
  · intro hL
    obtain ⟨M, ⟨hMsub, hMact⟩, hMuniq⟩ :=
      (isEffectAdditive_iff_existsUnique_subunitalMatrix hu).mp hL
    let φ := (coordPickerMatrixEquiv (r := r) hn).symm ⟨M, hMsub⟩
    have hMφ : coordPickerMatrix φ = M :=
      congrArg Subtype.val ((coordPickerMatrixEquiv (r := r) hn).apply_symm_apply ⟨M, hMsub⟩)
    have hLφ : L = coordPicker φ := by
      funext x; ext i
      rw [hMact x i, ← hMφ, coordPickerMatrix_mulVec, coordPicker_apply]
    refine ⟨φ, hLφ, fun ψ hψ ↦ ?_⟩
    have hMψ : coordPickerMatrix ψ = M := by
      refine hMuniq (coordPickerMatrix ψ) ⟨isEndoSubunital_coordPickerMatrix ψ, fun x i ↦ ?_⟩
      rw [hψ, coordPicker_apply, coordPickerMatrix_mulVec]
    exact (coordPickerMatrixEquiv (r := r) hn).injective (Subtype.ext (hMψ.trans hMφ.symm))
  · rintro ⟨φ, rfl, _⟩
    have heq : coordPicker (n := n) φ =
        subunitalMap (coordPickerMatrix φ) (isEndoSubunital_coordPickerMatrix φ) := by
      funext x; ext i
      rw [coordPicker_apply, subunitalMap_apply, coordPickerMatrix_mulVec]
    rw [heq]
    exact isEffectAdditive_subunitalMap _ _

/-- **Corollary 5.6 (subunital matrix count)** (`\label{cor:homogeneous-power}`,
`finite_mv_sequential_article_novelty.tex:441–443`): for $\mathbf{u} = (n, \dots, n)$ with
$n \ge 1$, $\#\mathcal{M}(\mathbf{u}) = (r + 1)^r$. -/
theorem card_subunitalEndo_homog {r n : ℕ} (hn : 0 < n) :
    Nat.card (SubunitalEndo (Function.const (Fin r) n)) = (r + 1) ^ r := by
  rw [← Nat.card_congr (coordPickerMatrixEquiv (r := r) hn), Nat.card_fun, Nat.card_fin,
    Nat.card_fin]

/-- **Corollary 5.6 (`(S1)`+`(S2)` count on $E_{(n,\dots,n)}$)** (`\label{cor:homogeneous-power}`,
`finite_mv_sequential_article_novelty.tex:444–447`): for $\mathbf{u} = (n, \dots, n)$ with
$n \ge 1$, the number of `(S1)`+`(S2)` operations is `((r + 1)^r)^((n + 1)^r - 1)`. -/
theorem card_s12_homog {r n : ℕ} (hn : 0 < n) :
    Nat.card {op : SimplicialInterval (Function.const (Fin r) n) →
      SimplicialInterval (Function.const (Fin r) n) →
      SimplicialInterval (Function.const (Fin r) n) // IsS12 op} =
      ((r + 1) ^ r) ^ ((n + 1) ^ r - 1) := by
  have hu : ∀ i : Fin r, 0 < Function.const (Fin r) n i := fun _ ↦ hn
  rw [card_s12_simplicialInterval hu, card_subunitalEndo_homog hn]
  simp [Function.const]

/-- **Corollary 5.6 (`(S1)`+`(S2)` count on $C_n^r$)**: the
number of `(S1)`+`(S2)` operations on `Fin r → Chain n` ($n \ge 1$) is
`((r + 1)^r)^((n + 1)^r - 1)`. -/
theorem card_s12_piChain {r n : ℕ} (hn : 0 < n) :
    Nat.card {op : (Fin r → Chain n) → (Fin r → Chain n) → (Fin r → Chain n) // IsS12 op} =
      ((r + 1) ^ r) ^ ((n + 1) ^ r - 1) := by
  let e := simplicialIntervalPiIso (Function.const (Fin r) n)
  let eqv : {op : SimplicialInterval (Function.const (Fin r) n) →
      SimplicialInterval (Function.const (Fin r) n) →
      SimplicialInterval (Function.const (Fin r) n) // IsS12 op} ≃
      {op : (Fin r → Chain n) → (Fin r → Chain n) → (Fin r → Chain n) // IsS12 op} :=
    { toFun := fun op ↦ ⟨conjOp e op.1, (isS12_conjOp_iff e).mpr op.2⟩
      invFun := fun op ↦ ⟨conjOp e.symm op.1, (isS12_conjOp_iff e.symm).mpr op.2⟩
      left_inv := fun op ↦ Subtype.ext (conjOp_symm_conjOp e op.1)
      right_inv := fun op ↦ Subtype.ext (conjOp_symm_conjOp e.symm op.1) }
  rw [← Nat.card_congr eqv, card_s12_homog hn]

/-- **Remark 5.7** (`finite_mv_sequential_article_novelty.tex:460–462`): on $C_1^2$, the coordinate
swap $(x_1, x_2) \mapsto (x_2, x_1)$ is additive and distinct from both `0` and `id`. -/
theorem coordSwapC1Sq_additive :
    let swapMap : (Fin 2 → Chain 1) → (Fin 2 → Chain 1) := fun x i ↦ x (Equiv.swap 0 1 i)
    IsEffectAdditive swapMap ∧ swapMap ≠ 0 ∧ swapMap ≠ id := by
  intro swapMap
  refine ⟨?_, ?_, ?_⟩
  · rw [isEffectAdditive_def]
    intro x y z hxyz
    rw [padd_pi_eq_some_iff] at hxyz ⊢
    intro i
    exact hxyz (Equiv.swap 0 1 i)
  · intro h0
    have h1 := congrFun (congrFun h0 (fun _ ↦ (1 : Chain 1))) 0
    have hval := congrArg Chain.val h1
    simp [swapMap] at hval
  · intro hid
    let v : Fin 2 → Chain 1 := ![1, 0]
    have h1 := congrFun (congrFun hid v) 0
    have hval := congrArg Chain.val h1
    simp [swapMap, v] at hval

end CoordinatePickers

/-! ### 2. Permutation-Twisted Operations and Non-Uniqueness (Corollary 5.8) -/

section HomogeneousFlexibility

/-- Permutation action on $E_{(n, \dots, n)}$ induced by $\pi \in \mathfrak{S}_r$. -/
def permSimplicial {r n : ℕ} (π : Equiv.Perm (Fin r))
    (x : SimplicialInterval (Function.const (Fin r) n)) :
    SimplicialInterval (Function.const (Fin r) n) where
  toFun i := x (π i)
  le_bound i := x.apply_le_bound (π i)

@[simp]
theorem permSimplicial_apply {r n : ℕ} (π : Equiv.Perm (Fin r))
    (x : SimplicialInterval (Function.const (Fin r) n)) (i : Fin r) :
    permSimplicial π x i = x (π i) := by
  rfl

/-- `permSimplicial π` is an additive self-map of $E_{(n, \dots, n)}$. -/
theorem isEffectAdditive_permSimplicial {r n : ℕ} (π : Equiv.Perm (Fin r)) :
    IsEffectAdditive (permSimplicial (n := n) π) := by
  rw [isEffectAdditive_def]
  intro x y z hxyz
  rw [SimplicialInterval.padd_eq_some_iff] at hxyz ⊢
  intro i
  exact hxyz (π i)

/-- Permutation matrix $P \in M_r(\mathbb{N})$ associated to $\pi \in \mathfrak{S}_r$, with
$(P)_{i, j} = 1$ if $\pi(i) = j$ and $0$ otherwise
(`finite_mv_sequential_article_novelty.tex:465`). -/
def permMatrixOfPerm {r : ℕ} (π : Equiv.Perm (Fin r)) : Matrix (Fin r) (Fin r) ℕ :=
  Matrix.of fun i j ↦ if π i = j then 1 else 0

@[simp]
theorem permMatrixOfPerm_apply {r : ℕ} (π : Equiv.Perm (Fin r)) (i j : Fin r) :
    permMatrixOfPerm π i j = if π i = j then 1 else 0 := by
  rfl

/-- Every permutation matrix $P$ is $(n, \dots, n)$-subunital
(`finite_mv_sequential_article_novelty.tex:465`). -/
theorem isEndoSubunitalMatrix_permMatrixOfPerm {r : ℕ} (n : ℕ) (π : Equiv.Perm (Fin r)) :
    IsEndoSubunitalMatrix (Function.const (Fin r) n) (permMatrixOfPerm π) := by
  rw [isEndoSubunitalMatrix_iff]
  intro i
  change (∑ j : Fin r, (if π i = j then 1 else 0) * n) ≤ n
  simp

/-- The subunital map induced by `permMatrixOfPerm π` on $E_{(n, \dots, n)}$ is
`permSimplicial π` (`finite_mv_sequential_article_novelty.tex:465`). -/
theorem subunitalMap_permMatrixOfPerm {r n : ℕ} (π : Equiv.Perm (Fin r)) :
    subunitalMap (permMatrixOfPerm π) (isEndoSubunitalMatrix_permMatrixOfPerm n π) =
      permSimplicial (n := n) π := by
  funext x; ext i
  simp [subunitalMap_apply, permMatrixOfPerm_apply, Matrix.mulVec, dotProduct]

/-- The permutation-twisted `(S1)`–`(S3)` operation $\tau_P$ on $E_{(n, \dots, n)}$
(`\label{cor:homogeneous-flexibility}`, `finite_mv_sequential_article_novelty.tex:466–473`):
$\tau_P(0, x) = 0$, $\tau_P(\mathbf{u}, x) = x$, and $\tau_P(a, x) = P x$ for
$a \notin \{0, \mathbf{u}\}$. -/
def tauPermOp {r n : ℕ} (π : Equiv.Perm (Fin r))
    (a x : SimplicialInterval (Function.const (Fin r) n)) :
    SimplicialInterval (Function.const (Fin r) n) :=
  if a = 0 then 0 else if a = 1 then x else permSimplicial π x

/-- **Corollary 5.8 (`(S1)`–`(S3)` verification)** (`\label{cor:homogeneous-flexibility}`,
`finite_mv_sequential_article_novelty.tex:464–475`): for every permutation $\pi$, `tauPermOp π`
satisfies `(S1)`, `(S2)`, and `(S3)` on $E_{(n, \dots, n)}$. -/
theorem isS123_tauPermOp {r n : ℕ} (π : Equiv.Perm (Fin r)) :
    IsS123 (tauPermOp (n := n) π) := by
  rw [isS123_iff, isS1_iff, isS2_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    by_cases ha0 : a = 0
    · subst ha0
      rw [isEffectAdditive_def]
      intro x y z _
      simp [tauPermOp]
    · by_cases ha1 : a = 1
      · subst ha1
        rw [isEffectAdditive_def]
        intro x y z hxyz
        simpa [tauPermOp, ha0] using hxyz
      · have heq : tauPermOp (n := n) π a = permSimplicial π := by
          funext x; simp [tauPermOp, ha0, ha1]
        rw [heq]
        exact isEffectAdditive_permSimplicial π
  · intro x
    by_cases h10 : (1 : SimplicialInterval (Function.const (Fin r) n)) = 0
    · have hx0 : x = 0 := EffectAlgebra.le_zero_iff.mp (h10 ▸ le_one x)
      subst hx0
      simp [tauPermOp]
    · simp [tauPermOp, h10]
  · rw [isS3_iff_eq_zero]
    intro a x hax
    have hzero_right : ∀ b : SimplicialInterval (Function.const (Fin r) n),
        tauPermOp π b 0 = 0 := by
      intro b
      by_cases hb0 : b = 0
      · simp [tauPermOp, hb0]
      · by_cases hb1 : b = 1
        · simp [tauPermOp, hb1]
        · ext i; simp [tauPermOp, hb0, hb1]
    by_cases ha0 : a = 0
    · subst ha0; exact hzero_right x
    · by_cases ha1 : a = 1
      · subst ha1
        simp only [tauPermOp, ha0, ↓reduceIte] at hax
        subst hax
        simp [tauPermOp]
      · simp only [tauPermOp, ha0, ha1, ↓reduceIte] at hax
        have hx0 : x = 0 := by
          ext j
          have hj := congrArg (fun y : SimplicialInterval _ ↦ y (π.symm j)) hax
          simpa using hj
        subst hx0
        simp [tauPermOp]

/-- **Corollary 5.8 (distinctness from $\sigma_E$)**: when
$r \ge 2$, $n \ge 1$, and $\pi \neq \mathrm{id}$, `tauPermOp π ≠ sigmaOp`. -/
theorem tauPermOp_ne_sigmaOp {r n : ℕ} (hr : 2 ≤ r) (hn : 0 < n) {π : Equiv.Perm (Fin r)}
    (hπ : π ≠ 1) :
    tauPermOp (n := n) π ≠ sigmaOp := by
  have hu : ∀ j : Fin r, 0 < Function.const (Fin r) n j := fun _ ↦ hn
  have hex_i : ∃ i : Fin r, π i ≠ i := by
    by_contra hall
    push Not at hall
    exact hπ (Equiv.ext hall)
  obtain ⟨i, hi⟩ := hex_i
  let a := basisVec (Function.const (Fin r) n) hu ⟨0, by omega⟩
  have ha0 : a ≠ 0 := (isEffectAtom_iff.mp (isEffectAtom_basisVec hu ⟨0, by omega⟩)).1
  have ha1 : a ≠ 1 := by
    intro heq
    have h1 := congrArg (fun y : SimplicialInterval _ ↦ y ⟨1, by omega⟩) heq
    have h01 : (⟨1, by omega⟩ : Fin r) ≠ ⟨0, by omega⟩ := by
      intro h; have hval := congrArg Fin.val h; dsimp at hval; omega
    simp only [a, basisVec_apply, Pi.single_eq_of_ne h01, SimplicialInterval.one_apply,
      Function.const_apply] at h1
    omega
  let x := basisVec (Function.const (Fin r) n) hu (π i)
  intro heq
  have hval := congrArg (fun op ↦ op a x i) heq
  have hlhs : tauPermOp (n := n) π a x i = 1 := by
    simp [tauPermOp, ha0, ha1, x]
  have hrhs : sigmaOp a x i = 0 := by
    rw [sigmaOp_of_ne_zero ha0]
    simp [x, Ne.symm hi]
  omega

/-- **Corollary 5.8 (failure of rank-one `(S3)` uniqueness on $C_n^r$ for $r \ge 2$)**
(`\label{cor:homogeneous-flexibility}`, `finite_mv_sequential_article_novelty.tex:476–477`): for
every $r \ge 2$ and $n \ge 1$, $C_n^r$ (`Fin r → Chain n`) admits an `(S1)`–`(S3)` operation
distinct from $\sigma_{C_n^r}$. -/
theorem exists_isS123_ne_sigmaOp_piChain {r n : ℕ} (hr : 2 ≤ r) (hn : 0 < n) :
    ∃ op : (Fin r → Chain n) → (Fin r → Chain n) → (Fin r → Chain n),
      IsS123 op ∧ op ≠ sigmaOp := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h; have hval := congrArg Fin.val h; dsimp [i₀, i₁] at hval; omega
  let π : Equiv.Perm (Fin r) := Equiv.swap i₀ i₁
  have hπ : π ≠ 1 := by
    intro h1
    have hswap := Equiv.Perm.ext_iff.mp h1 i₀
    simp [π, Equiv.swap_apply_left] at hswap
    exact hi01 hswap.symm
  let e : EffectAlgIso (SimplicialInterval (Function.const (Fin r) n)) (Fin r → Chain n) :=
    simplicialIntervalPiIso (Function.const (Fin r) n)
  refine ⟨conjOp e (tauPermOp (n := n) π),
    (isS123_conjOp_iff e).mpr (isS123_tauPermOp π), ?_⟩
  intro heq
  apply tauPermOp_ne_sigmaOp hr hn hπ
  funext a x
  have hconj := congrFun (congrFun heq (e a)) (e x)
  rw [conjOp_apply, e.symm_apply_apply, e.symm_apply_apply] at hconj
  apply e.toEquiv.injective
  change e (tauPermOp π a x) = e (sigmaOp a x)
  rw [hconj]
  by_cases ha0 : a = 0
  · subst ha0; simp [e.map_zero]
  · have hea0 : e a ≠ 0 := fun h ↦ ha0 (e.toEquiv.injective (h.trans e.map_zero.symm))
    rw [sigmaOp_of_ne_zero ha0, sigmaOp_of_ne_zero hea0]

end HomogeneousFlexibility

end Papers.arxiv_2604_03324
