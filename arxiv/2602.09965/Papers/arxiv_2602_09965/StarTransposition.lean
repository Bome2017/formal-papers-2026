module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, "List and total colorings
   of multiset permutation graphs", arXiv:2602.09965, https://arxiv.org/abs/2602.09965. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Papers.arxiv_2602_09965.PrefixInvolution
public import Papers.arxiv_2602_09965.MultisetCount

/-!
# Multiset Star Transposition Graphs $ST_k^\ell$

Formalizes the multiset star transposition graphs $ST_k^\ell$ on `MultisetPerm k ℓ` from
Section 2 of Italo J. Dejter, *"List and total colorings of multiset permutation graphs"*
(`arXiv:2602.09965`, `te021026.tex`), establishing regularity `(k - 1) * ℓ`, extended girth bound
`6 ≤ egirth`, symbol and tail-position graph automorphisms, vertex transitivity, connectedness,
and the $\ell = 1$ Cayley graph isomorphism $ST_k^1 \cong \mathrm{Cay}(Sym_k, \{(0\;i)\})$.

## Main declarations

- **Graph definition and local structure**: `starTranspositionGraph`,
  `starTranspositionGraph_def`, `instDecidableRelStarTranspositionGraphAdj`,
  `starTranspositionGraph_adj_iff`, `starTranspositionGraph_adj_swapZero`,
  `starTranspositionGraph_adj_swapZero_iff`, `starTranspositionGraph_unique_index`,
  `isRegularOfDegree_starTranspositionGraph`, `three_lt_egirth_starTranspositionGraph`,
  `six_le_egirth_starTranspositionGraph`.
- **Symmetries, connectedness, and the $\ell = 1$ Cayley graph**: `symbolPermActStarIso`,
  `symbolPermActStarIso_apply`, `symbolPermActStarIso_symm_apply`, `tailPermActStarIso`,
  `tailPermActStarIso_apply`, `tailPermActStarIso_symm_apply`,
  `vertexTransitive_starTranspositionGraph`, `isVertexTransitive_starTranspositionGraph`,
  `connected_starTranspositionGraph`, `multisetPerm_one_bijective`,
  `starTranspositionOneEquivCayley`, `starTranspositionOneEquivCayley_apply`,
  `starTranspositionOneEquivCayley_symm_apply`.

## Source correspondence

Corresponds to `te021026.tex` (`arXiv:2602.09965`):
- Section 2 (`\label{s2}`, lines 101–128): `starTranspositionGraph`,
  `starTranspositionGraph_adj_iff`, `isRegularOfDegree_starTranspositionGraph`,
  `six_le_egirth_starTranspositionGraph`, `isVertexTransitive_starTranspositionGraph`,
  `connected_starTranspositionGraph`, `starTranspositionOneEquivCayley`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_09965

open SimpleGraph

/-! ### 1. Definition, Regularity, and Girth Bound $6 \le \mathrm{egirth}(ST_k^\ell)$ -/

section StarTranspositionGraph

/-- The multiset star transposition graph $ST_k^\ell$ on `MultisetPerm k ℓ`, whose edges swap
position `0` with any nonzero position carrying a symbol distinct from the initial entry. -/
def starTranspositionGraph (k ℓ : ℕ) : SimpleGraph (MultisetPerm k ℓ) :=
  involutionPermGraph k ℓ (fun _ ↦ 1)

/-- Definitional unfolding of `starTranspositionGraph`. -/
theorem starTranspositionGraph_def (k ℓ : ℕ) :
    starTranspositionGraph k ℓ = involutionPermGraph k ℓ (fun _ ↦ 1) := rfl

/-- Computable decidability of adjacency in `starTranspositionGraph k ℓ`. -/
instance instDecidableRelStarTranspositionGraphAdj (k ℓ : ℕ) :
    DecidableRel (starTranspositionGraph k ℓ).Adj :=
  instDecidableRelInvolutionPermGraphAdj k ℓ (fun _ ↦ 1)

private lemma permAct_prefixAction_one_eq_swapZero {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (u : MultisetPerm k ℓ) (hpos : 0 < k * ℓ) (i : Fin (k * ℓ)) :
    u.permAct (prefixAction hpos (fun _ ↦ 1) i) = u.swapZero hk hℓ i := by
  refine MultisetPerm.ext fun j ↦ ?_
  have hz : (⟨0, hpos⟩ : Fin (k * ℓ)) = MultisetPerm.zeroFin hk hℓ :=
    Fin.ext (MultisetPerm.val_zeroFin hk hℓ).symm
  rw [MultisetPerm.permAct_apply, prefixAction_one, hz, MultisetPerm.swapZero_apply]

/-- Adjacency characterization for `starTranspositionGraph k ℓ` when `0 < k` and `0 < ℓ` in terms
of `MultisetPerm.swapZero`. -/
theorem starTranspositionGraph_adj_iff {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {u v : MultisetPerm k ℓ} :
    (starTranspositionGraph k ℓ).Adj u v ↔
      ∃ i : Fin (k * ℓ),
        i ≠ MultisetPerm.zeroFin hk hℓ ∧
          u (MultisetPerm.zeroFin hk hℓ) ≠ u i ∧ v = u.swapZero hk hℓ i := by
  rw [starTranspositionGraph_def, involutionPermGraph_adj_iff (isPrefixInvolution_one (k * ℓ))]
  let hpos : 0 < k * ℓ := Nat.mul_pos hk hℓ
  have hz : ∀ hpos' : 0 < k * ℓ, (⟨0, hpos'⟩ : Fin (k * ℓ)) = MultisetPerm.zeroFin hk hℓ :=
    fun _ ↦ Fin.ext (MultisetPerm.val_zeroFin hk hℓ).symm
  constructor
  · rintro ⟨hpos', i, hi0, hne, rfl⟩
    refine ⟨i, fun hiz ↦ hi0 ?_, ?_, permAct_prefixAction_one_eq_swapZero hk hℓ u hpos' i⟩
    · rw [hiz, MultisetPerm.val_zeroFin]
    · rwa [hz hpos'] at hne
  · rintro ⟨i, hiz, hne, rfl⟩
    refine ⟨hpos, i, fun hi0 ↦ hiz (Fin.ext ?_), ?_,
      (permAct_prefixAction_one_eq_swapZero hk hℓ u hpos i).symm⟩
    · rw [hi0, MultisetPerm.val_zeroFin]
    · rwa [hz hpos]

/-- Swapping position `0` with position `i` yields a neighbor in `starTranspositionGraph k ℓ`
whenever `u 0 ≠ u i`. -/
theorem starTranspositionGraph_adj_swapZero {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (u : MultisetPerm k ℓ) {i : Fin (k * ℓ)}
    (hne : u (MultisetPerm.zeroFin hk hℓ) ≠ u i) :
    (starTranspositionGraph k ℓ).Adj u (u.swapZero hk hℓ i) := by
  rw [starTranspositionGraph_adj_iff hk hℓ]
  exact ⟨i, fun h ↦ hne (congrArg u h.symm), hne, rfl⟩

/-- Uniqueness of the star-transposition index: if `u 0 ≠ u i₁`, `u 0 ≠ u i₂`, and
`u.swapZero hk hℓ i₁ = u.swapZero hk hℓ i₂`, then `i₁ = i₂`. -/
theorem starTranspositionGraph_unique_index {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {u : MultisetPerm k ℓ} {i₁ i₂ : Fin (k * ℓ)}
    (hu₁ : u (MultisetPerm.zeroFin hk hℓ) ≠ u i₁)
    (hu₂ : u (MultisetPerm.zeroFin hk hℓ) ≠ u i₂)
    (heq : u.swapZero hk hℓ i₁ = u.swapZero hk hℓ i₂) :
    i₁ = i₂ := by
  let hpos : 0 < k * ℓ := Nat.mul_pos hk hℓ
  have hz : (⟨0, hpos⟩ : Fin (k * ℓ)) = MultisetPerm.zeroFin hk hℓ :=
    Fin.ext (MultisetPerm.val_zeroFin hk hℓ).symm
  apply involutionPermGraph_unique_index (hpos := hpos) (isPrefixInvolution_one (k * ℓ))
  · rwa [hz]
  · rwa [hz]
  · rwa [permAct_prefixAction_one_eq_swapZero hk hℓ u hpos i₁,
      permAct_prefixAction_one_eq_swapZero hk hℓ u hpos i₂]

@[simp]
theorem starTranspositionGraph_adj_swapZero_iff {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (u : MultisetPerm k ℓ) (i : Fin (k * ℓ)) :
    (starTranspositionGraph k ℓ).Adj u (u.swapZero hk hℓ i) ↔
      u (MultisetPerm.zeroFin hk hℓ) ≠ u i := by
  refine ⟨fun hadj ↦ ?_, starTranspositionGraph_adj_swapZero hk hℓ u⟩
  rw [starTranspositionGraph_adj_iff hk hℓ] at hadj
  obtain ⟨j, _, hnej, heq⟩ := hadj
  intro heqi
  have hsame : u.swapZero hk hℓ i = u := by
    refine MultisetPerm.ext fun m ↦ ?_
    rw [MultisetPerm.swapZero_apply]
    by_cases hm0 : m = MultisetPerm.zeroFin hk hℓ
    · rw [hm0, Equiv.swap_apply_left, heqi]
    · by_cases hmi : m = i
      · rw [hmi, Equiv.swap_apply_right, ← heqi]
      · rw [Equiv.swap_apply_of_ne_of_ne hm0 hmi]
  exact MultisetPerm.swapZero_ne_self_of_ne hk hℓ hnej.symm (heq.symm.trans hsame)

/-- For `0 < k` and `0 < ℓ`, `starTranspositionGraph k ℓ` is regular of degree `(k - 1) * ℓ`. -/
theorem isRegularOfDegree_starTranspositionGraph {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (starTranspositionGraph k ℓ).IsRegularOfDegree ((k - 1) * ℓ) :=
  isRegularOfDegree_involutionPermGraph hk hℓ (isPrefixInvolution_one (k * ℓ))

/-- Every multiset star transposition graph `starTranspositionGraph k ℓ` has extended girth
strictly greater than `3`. -/
theorem three_lt_egirth_starTranspositionGraph (k ℓ : ℕ) :
    (3 : ℕ∞) < (starTranspositionGraph k ℓ).egirth :=
  three_lt_egirth_involutionPermGraph (isPrefixInvolution_one (k * ℓ))

private lemma four_step_index_mem {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {x₀ x₁ x₂ x₃ : MultisetPerm k ℓ} {j₁ j₂ j₃ j₄ : Fin (k * ℓ)}
    (hj₁z : j₁ ≠ MultisetPerm.zeroFin hk hℓ)
    (hx₀ : x₀ (MultisetPerm.zeroFin hk hℓ) ≠ x₀ j₁)
    (h1 : x₁ = x₀.swapZero hk hℓ j₁)
    (h2 : x₂ = x₁.swapZero hk hℓ j₂)
    (h3 : x₃ = x₂.swapZero hk hℓ j₃)
    (h4 : x₀ = x₃.swapZero hk hℓ j₄) :
    j₁ = j₂ ∨ j₁ = j₃ ∨ j₁ = j₄ := by
  by_contra! hne
  rcases hne with ⟨h12, h13, h14⟩
  have hval : x₀ j₁ = x₀ (MultisetPerm.zeroFin hk hℓ) := by
    calc
      x₀ j₁ = x₃.swapZero hk hℓ j₄ j₁ := congrArg (fun w : MultisetPerm k ℓ ↦ w j₁) h4
      _ = x₃ j₁ := MultisetPerm.swapZero_apply_of_ne hk hℓ x₃ hj₁z h14
      _ = x₂.swapZero hk hℓ j₃ j₁ := congrArg (fun w : MultisetPerm k ℓ ↦ w j₁) h3
      _ = x₂ j₁ := MultisetPerm.swapZero_apply_of_ne hk hℓ x₂ hj₁z h13
      _ = x₁.swapZero hk hℓ j₂ j₁ := congrArg (fun w : MultisetPerm k ℓ ↦ w j₁) h2
      _ = x₁ j₁ := MultisetPerm.swapZero_apply_of_ne hk hℓ x₁ hj₁z h12
      _ = x₀.swapZero hk hℓ j₁ j₁ := congrArg (fun w : MultisetPerm k ℓ ↦ w j₁) h1
      _ = x₀ (MultisetPerm.zeroFin hk hℓ) := MultisetPerm.swapZero_apply_self hk hℓ x₀ j₁
  exact hx₀ hval.symm

private lemma not_four_cycle_starTranspositionGraph {k ℓ : ℕ}
    {v₀ v₁ v₂ v₃ : MultisetPerm k ℓ}
    (h₁ : (starTranspositionGraph k ℓ).Adj v₀ v₁)
    (h₂ : (starTranspositionGraph k ℓ).Adj v₁ v₂)
    (h₃ : (starTranspositionGraph k ℓ).Adj v₂ v₃)
    (h₄ : (starTranspositionGraph k ℓ).Adj v₃ v₀)
    (hne₀₂ : v₀ ≠ v₂) (hne₁₃ : v₁ ≠ v₃) : False := by
  have h₁' := (involutionPermGraph_adj_iff (isPrefixInvolution_one (k * ℓ))).mp h₁
  obtain ⟨hpos, _⟩ := h₁'
  have hk : 0 < k := Nat.pos_of_mul_pos_right hpos
  have hℓ : 0 < ℓ := Nat.pos_of_mul_pos_left hpos
  rw [starTranspositionGraph_adj_iff hk hℓ] at h₁ h₂ h₃ h₄
  obtain ⟨i₁, hi₁z, hv₀, eq₁⟩ := h₁
  obtain ⟨i₂, hi₂z, hv₁, eq₂⟩ := h₂
  obtain ⟨i₃, _, _, eq₃⟩ := h₃
  obtain ⟨i₄, _, _, eq₄⟩ := h₄
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hne₀₂ (by rw [eq₂, eq₁, h, MultisetPerm.swapZero_swapZero])
  have hi₂₃ : i₂ ≠ i₃ := fun h ↦ hne₁₃ (by rw [eq₃, eq₂, h, MultisetPerm.swapZero_swapZero])
  have hi₄₁ : i₄ ≠ i₁ := fun h ↦ hne₁₃ (by rw [eq₁, eq₄, h, MultisetPerm.swapZero_swapZero])
  have hmem₁ := four_step_index_mem hk hℓ hi₁z hv₀ eq₁ eq₂ eq₃ eq₄
  have hi₁₃ : i₁ = i₃ := by
    rcases hmem₁ with h | h | h
    · exact absurd h hi₁₂
    · exact h
    · exact absurd h.symm hi₄₁
  have hmem₂ := four_step_index_mem hk hℓ hi₂z hv₁ eq₂ eq₃ eq₄ eq₁
  have hi₂₄ : i₂ = i₄ := by
    rcases hmem₂ with h | h | h
    · exact absurd h hi₂₃
    · exact h
    · exact absurd h.symm hi₁₂
  subst hi₁₃
  subst hi₂₄
  let z := MultisetPerm.zeroFin hk hℓ
  have hz_eq : v₀ z = v₀ i₁ := by
    calc
      v₀ z = v₃.swapZero hk hℓ i₂ z := congrArg (fun w : MultisetPerm k ℓ ↦ w z) eq₄
      _ = v₃ i₂ := MultisetPerm.swapZero_apply_zeroFin hk hℓ v₃ i₂
      _ = v₂.swapZero hk hℓ i₁ i₂ := congrArg (fun w : MultisetPerm k ℓ ↦ w i₂) eq₃
      _ = v₂ i₂ := MultisetPerm.swapZero_apply_of_ne hk hℓ v₂ hi₂z hi₁₂.symm
      _ = v₁.swapZero hk hℓ i₂ i₂ := congrArg (fun w : MultisetPerm k ℓ ↦ w i₂) eq₂
      _ = v₁ z := MultisetPerm.swapZero_apply_self hk hℓ v₁ i₂
      _ = v₀.swapZero hk hℓ i₁ z := congrArg (fun w : MultisetPerm k ℓ ↦ w z) eq₁
      _ = v₀ i₁ := MultisetPerm.swapZero_apply_zeroFin hk hℓ v₀ i₁
  exact hv₀ hz_eq

private lemma five_step_index_mem {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {x₀ x₁ x₂ x₃ x₄ : MultisetPerm k ℓ} {j₁ j₂ j₃ j₄ j₅ : Fin (k * ℓ)}
    (hj₁z : j₁ ≠ MultisetPerm.zeroFin hk hℓ)
    (hx₀ : x₀ (MultisetPerm.zeroFin hk hℓ) ≠ x₀ j₁)
    (h1 : x₁ = x₀.swapZero hk hℓ j₁)
    (h2 : x₂ = x₁.swapZero hk hℓ j₂)
    (h3 : x₃ = x₂.swapZero hk hℓ j₃)
    (h4 : x₄ = x₃.swapZero hk hℓ j₄)
    (h5 : x₀ = x₄.swapZero hk hℓ j₅) :
    j₁ = j₂ ∨ j₁ = j₃ ∨ j₁ = j₄ ∨ j₁ = j₅ := by
  by_contra! hne
  rcases hne with ⟨h12, h13, h14, h15⟩
  have hval : x₀ j₁ = x₀ (MultisetPerm.zeroFin hk hℓ) := by
    calc
      x₀ j₁ = x₄.swapZero hk hℓ j₅ j₁ := congrArg (fun w : MultisetPerm k ℓ ↦ w j₁) h5
      _ = x₄ j₁ := MultisetPerm.swapZero_apply_of_ne hk hℓ x₄ hj₁z h15
      _ = x₃.swapZero hk hℓ j₄ j₁ := congrArg (fun w : MultisetPerm k ℓ ↦ w j₁) h4
      _ = x₃ j₁ := MultisetPerm.swapZero_apply_of_ne hk hℓ x₃ hj₁z h14
      _ = x₂.swapZero hk hℓ j₃ j₁ := congrArg (fun w : MultisetPerm k ℓ ↦ w j₁) h3
      _ = x₂ j₁ := MultisetPerm.swapZero_apply_of_ne hk hℓ x₂ hj₁z h13
      _ = x₁.swapZero hk hℓ j₂ j₁ := congrArg (fun w : MultisetPerm k ℓ ↦ w j₁) h2
      _ = x₁ j₁ := MultisetPerm.swapZero_apply_of_ne hk hℓ x₁ hj₁z h12
      _ = x₀.swapZero hk hℓ j₁ j₁ := congrArg (fun w : MultisetPerm k ℓ ↦ w j₁) h1
      _ = x₀ (MultisetPerm.zeroFin hk hℓ) := MultisetPerm.swapZero_apply_self hk hℓ x₀ j₁
  exact hx₀ hval.symm

private lemma not_five_cycle_starTranspositionGraph {k ℓ : ℕ}
    {v₀ v₁ v₂ v₃ v₄ : MultisetPerm k ℓ}
    (h₁ : (starTranspositionGraph k ℓ).Adj v₀ v₁)
    (h₂ : (starTranspositionGraph k ℓ).Adj v₁ v₂)
    (h₃ : (starTranspositionGraph k ℓ).Adj v₂ v₃)
    (h₄ : (starTranspositionGraph k ℓ).Adj v₃ v₄)
    (h₅ : (starTranspositionGraph k ℓ).Adj v₄ v₀)
    (hne₀₂ : v₀ ≠ v₂) (hne₁₃ : v₁ ≠ v₃) (hne₂₄ : v₂ ≠ v₄)
    (hne₃₀ : v₃ ≠ v₀) (hne₄₁ : v₄ ≠ v₁) : False := by
  have h₁' := (involutionPermGraph_adj_iff (isPrefixInvolution_one (k * ℓ))).mp h₁
  obtain ⟨hpos, _⟩ := h₁'
  have hk : 0 < k := Nat.pos_of_mul_pos_right hpos
  have hℓ : 0 < ℓ := Nat.pos_of_mul_pos_left hpos
  rw [starTranspositionGraph_adj_iff hk hℓ] at h₁ h₂ h₃ h₄ h₅
  obtain ⟨i₁, hi₁z, hv₀, eq₁⟩ := h₁
  obtain ⟨i₂, hi₂z, hv₁, eq₂⟩ := h₂
  obtain ⟨i₃, hi₃z, hv₂, eq₃⟩ := h₃
  obtain ⟨i₄, hi₄z, hv₃, eq₄⟩ := h₄
  obtain ⟨i₅, hi₅z, hv₄, eq₅⟩ := h₅
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hne₀₂ (by rw [eq₂, eq₁, h, MultisetPerm.swapZero_swapZero])
  have hi₂₃ : i₂ ≠ i₃ := fun h ↦ hne₁₃ (by rw [eq₃, eq₂, h, MultisetPerm.swapZero_swapZero])
  have hi₃₄ : i₃ ≠ i₄ := fun h ↦ hne₂₄ (by rw [eq₄, eq₃, h, MultisetPerm.swapZero_swapZero])
  have hi₄₅ : i₄ ≠ i₅ := fun h ↦ hne₃₀.symm (by rw [eq₅, eq₄, h, MultisetPerm.swapZero_swapZero])
  have hi₅₁ : i₅ ≠ i₁ := fun h ↦ hne₄₁.symm (by rw [eq₁, eq₅, h, MultisetPerm.swapZero_swapZero])
  have m₁ := five_step_index_mem hk hℓ hi₁z hv₀ eq₁ eq₂ eq₃ eq₄ eq₅
  have m₂ := five_step_index_mem hk hℓ hi₂z hv₁ eq₂ eq₃ eq₄ eq₅ eq₁
  have m₃ := five_step_index_mem hk hℓ hi₃z hv₂ eq₃ eq₄ eq₅ eq₁ eq₂
  have m₄ := five_step_index_mem hk hℓ hi₄z hv₃ eq₄ eq₅ eq₁ eq₂ eq₃
  have m₅ := five_step_index_mem hk hℓ hi₅z hv₄ eq₅ eq₁ eq₂ eq₃ eq₄
  grind

/-- Every multiset star transposition graph `starTranspositionGraph k ℓ` has extended girth at
least `6` (it contains no `3`-, `4`-, or `5`-cycles). -/
theorem six_le_egirth_starTranspositionGraph (k ℓ : ℕ) :
    (6 : ℕ∞) ≤ (starTranspositionGraph k ℓ).egirth := by
  rw [le_egirth]
  have htri := three_lt_egirth_iff_forall_adj.mp (three_lt_egirth_starTranspositionGraph k ℓ)
  intro v₀ w hw
  have hlen : 3 ≤ w.length := hw.three_le_length
  cases w with
  | nil => simp at hlen
  | @cons _ v₁ _ h₁ w₁ =>
    cases w₁ with
    | nil => exact False.elim ((starTranspositionGraph k ℓ).loopless.irrefl v₀ h₁)
    | @cons _ v₂ _ h₂ w₂ =>
      cases w₂ with
      | nil => simp at hlen
      | @cons _ v₃ _ h₃ w₃ =>
        cases w₃ with
        | nil => exact False.elim (htri v₀ v₁ v₂ h₁ h₂ h₃)
        | @cons _ v₄ _ h₄ w₄ =>
          cases w₄ with
          | nil =>
            have hnodup : [v₁, v₂, v₃, v₀].Nodup := by
              simpa [Walk.support_cons] using hw.support_nodup
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
            exact False.elim
              (not_four_cycle_starTranspositionGraph h₁ h₂ h₃ h₄
                (Ne.symm hnodup.2.1.2) hnodup.1.2.1)
          | @cons _ v₅ _ h₅ w₅ =>
            cases w₅ with
            | nil =>
              have hnodup : [v₁, v₂, v₃, v₄, v₀].Nodup := by
                simpa [Walk.support_cons] using hw.support_nodup
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                not_or] at hnodup
              exact False.elim
                (not_five_cycle_starTranspositionGraph h₁ h₂ h₃ h₄ h₅
                  (Ne.symm hnodup.2.1.2.2) hnodup.1.2.1 hnodup.2.1.2.1
                  hnodup.2.2.1.2 (Ne.symm hnodup.1.2.2.1))
            | cons _ _ =>
              simp only [Walk.length_cons]
              norm_cast
              omega

end StarTranspositionGraph

/-! ### 2. Automorphisms, Vertex Transitivity, Connectedness, and the $\ell = 1$ Cayley Graph -/

section SymmetriesAndConnectivity

/-- Left symbol permutations `τ : Equiv.Perm (Fin k)` act as graph automorphisms of
`starTranspositionGraph k ℓ`. -/
def symbolPermActStarIso {k ℓ : ℕ} (τ : Equiv.Perm (Fin k)) :
    starTranspositionGraph k ℓ ≃g starTranspositionGraph k ℓ where
  toFun := MultisetPerm.symbolPermAct τ
  invFun := MultisetPerm.symbolPermAct τ⁻¹
  left_inv u := by
    rw [← MultisetPerm.symbolPermAct_mul, inv_mul_cancel, MultisetPerm.symbolPermAct_one]
  right_inv u := by
    rw [← MultisetPerm.symbolPermAct_mul, mul_inv_cancel, MultisetPerm.symbolPermAct_one]
  map_rel_iff' {u v} := by
    simp only [starTranspositionGraph_def,
      involutionPermGraph_adj_iff (isPrefixInvolution_one (k * ℓ)), Equiv.coe_fn_mk]
    refine exists_congr fun hpos ↦ exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
    refine and_congr ?_ ?_
    · simp [MultisetPerm.symbolPermAct_apply, τ.injective.ne_iff]
    · constructor
      · intro hv
        have h := congrArg (MultisetPerm.symbolPermAct τ⁻¹) hv
        rwa [← MultisetPerm.symbolPermAct_mul, inv_mul_cancel, MultisetPerm.symbolPermAct_one,
          MultisetPerm.symbolPermAct_permAct, ← MultisetPerm.symbolPermAct_mul, inv_mul_cancel,
          MultisetPerm.symbolPermAct_one] at h
      · rintro rfl
        rw [MultisetPerm.symbolPermAct_permAct]

@[simp, grind =]
theorem symbolPermActStarIso_apply {k ℓ : ℕ} (τ : Equiv.Perm (Fin k))
    (u : MultisetPerm k ℓ) :
    symbolPermActStarIso τ u = MultisetPerm.symbolPermAct τ u := rfl

@[simp, grind =]
theorem symbolPermActStarIso_symm_apply {k ℓ : ℕ} (τ : Equiv.Perm (Fin k))
    (u : MultisetPerm k ℓ) :
    (symbolPermActStarIso τ).symm u = MultisetPerm.symbolPermAct τ⁻¹ u := rfl

private lemma adj_permAct_of_fix_zero {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {σ : Equiv.Perm (Fin (k * ℓ))}
    (hσ : σ (MultisetPerm.zeroFin hk hℓ) = MultisetPerm.zeroFin hk hℓ)
    {u v : MultisetPerm k ℓ}
    (hadj : (starTranspositionGraph k ℓ).Adj u v) :
    (starTranspositionGraph k ℓ).Adj (u.permAct σ) (v.permAct σ) := by
  let z := MultisetPerm.zeroFin hk hℓ
  have hσ_inv_apply : ∀ x, σ (σ⁻¹ x) = x := fun x ↦ σ.apply_symm_apply x
  have hσinv : σ⁻¹ z = z := σ.injective ((hσ_inv_apply z).trans hσ.symm)
  rw [starTranspositionGraph_adj_iff hk hℓ] at hadj ⊢
  obtain ⟨i, hiz, hne, rfl⟩ := hadj
  refine ⟨σ⁻¹ i, fun h ↦ hiz ?_, ?_, ?_⟩
  · have h' := congrArg σ h
    exact (hσ_inv_apply i).symm.trans (h'.trans hσ)
  · simpa [z, MultisetPerm.permAct_apply, hσ] using hne
  · refine MultisetPerm.ext fun j ↦ ?_
    simp only [MultisetPerm.permAct_apply, MultisetPerm.swapZero_apply]
    congr 1
    by_cases hjz : j = z
    · rw [hjz, hσ, Equiv.swap_apply_left, Equiv.swap_apply_left, hσ_inv_apply]
    · by_cases hji : j = σ⁻¹ i
      · rw [hji, hσ_inv_apply, Equiv.swap_apply_right, Equiv.swap_apply_right, hσ]
      · have hσjz : σ j ≠ z := fun h ↦ hjz (σ.injective (h.trans hσ.symm))
        have hσji : σ j ≠ i := fun h ↦ hji (by
          have h' := congrArg (fun x : Fin (k * ℓ) ↦ σ⁻¹ x) h
          simpa using h')
        rw [Equiv.swap_apply_of_ne_of_ne hσjz hσji, Equiv.swap_apply_of_ne_of_ne hjz hji]

/-- Right position permutations `σ : Equiv.Perm (Fin (k * ℓ))` fixing position `0` act as graph
automorphisms of `starTranspositionGraph k ℓ`. -/
def tailPermActStarIso {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (σ : Equiv.Perm (Fin (k * ℓ)))
    (hσ : σ (MultisetPerm.zeroFin hk hℓ) = MultisetPerm.zeroFin hk hℓ) :
    starTranspositionGraph k ℓ ≃g starTranspositionGraph k ℓ where
  toFun u := u.permAct σ
  invFun u := u.permAct σ⁻¹
  left_inv u := u.permAct_inv_permAct σ
  right_inv u := u.permAct_permAct_inv σ
  map_rel_iff' {u v} := by
    have hσinv : σ⁻¹ (MultisetPerm.zeroFin hk hℓ) = MultisetPerm.zeroFin hk hℓ :=
      σ.injective ((σ.apply_symm_apply _).trans hσ.symm)
    refine ⟨fun h ↦ ?_, adj_permAct_of_fix_zero hk hℓ hσ⟩
    simpa using adj_permAct_of_fix_zero hk hℓ hσinv h

@[simp, grind =]
theorem tailPermActStarIso_apply {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (σ : Equiv.Perm (Fin (k * ℓ)))
    (hσ : σ (MultisetPerm.zeroFin hk hℓ) = MultisetPerm.zeroFin hk hℓ)
    (u : MultisetPerm k ℓ) :
    tailPermActStarIso hk hℓ σ hσ u = u.permAct σ := rfl

@[simp, grind =]
theorem tailPermActStarIso_symm_apply {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (σ : Equiv.Perm (Fin (k * ℓ)))
    (hσ : σ (MultisetPerm.zeroFin hk hℓ) = MultisetPerm.zeroFin hk hℓ)
    (u : MultisetPerm k ℓ) :
    (tailPermActStarIso hk hℓ σ hσ).symm u = u.permAct σ⁻¹ := rfl

/-- Vertex transitivity of $ST_k^\ell$: for `0 < k`, `0 < ℓ`, and any vertices
`u, v : MultisetPerm k ℓ`, there exists a graph automorphism of `starTranspositionGraph k ℓ`
mapping `u` to `v`. -/
theorem vertexTransitive_starTranspositionGraph {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (u v : MultisetPerm k ℓ) :
    ∃ e : starTranspositionGraph k ℓ ≃g starTranspositionGraph k ℓ, e u = v := by
  let z := MultisetPerm.zeroFin hk hℓ
  let τ : Equiv.Perm (Fin k) := Equiv.swap (u z) (v z)
  let e₁ := symbolPermActStarIso (ℓ := ℓ) τ
  let u₁ : MultisetPerm k ℓ := e₁ u
  have hu₁z : u₁ z = v z := by
    simp [u₁, e₁, τ]
  obtain ⟨α, hα⟩ := MultisetPerm.surjective_canonicalWord_permAct k ℓ hℓ u₁
  obtain ⟨β, hβ⟩ := MultisetPerm.surjective_canonicalWord_permAct k ℓ hℓ v
  let ρ : Equiv.Perm (Fin (k * ℓ)) := α⁻¹ * β
  have hρ : u₁.permAct ρ = v := by
    rw [← hα, ← MultisetPerm.permAct_mul, ← mul_assoc, mul_inv_cancel, one_mul, hβ]
  have hu₁ρz : u₁ (ρ z) = u₁ z := by
    calc
      u₁ (ρ z) = (u₁.permAct ρ) z := rfl
      _ = v z := congrArg (· z) hρ
      _ = u₁ z := hu₁z.symm
  let σ : Equiv.Perm (Fin (k * ℓ)) := Equiv.swap z (ρ z) * ρ
  have hσz : σ z = z := by
    simp [σ]
  let e₂ := tailPermActStarIso hk hℓ σ hσz
  refine ⟨e₁.trans e₂, ?_⟩
  change u₁.permAct σ = v
  rw [← hρ]
  refine MultisetPerm.ext fun j ↦ ?_
  simp only [MultisetPerm.permAct_apply, σ, Equiv.Perm.mul_apply]
  by_cases hjz : ρ j = z
  · rw [hjz, Equiv.swap_apply_left, hu₁ρz]
  · by_cases hjρz : ρ j = ρ z
    · rw [hjρz, Equiv.swap_apply_right, hu₁ρz]
    · rw [Equiv.swap_apply_of_ne_of_ne hjz hjρz]

/-- For `0 < k` and `0 < ℓ`, `starTranspositionGraph k ℓ` is vertex-transitive
(`SimpleGraph.IsVertexTransitive`). -/
theorem isVertexTransitive_starTranspositionGraph {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (starTranspositionGraph k ℓ).IsVertexTransitive :=
  SimpleGraph.isVertexTransitive_iff.mpr (vertexTransitive_starTranspositionGraph hk hℓ)

private def tailMismatchCard {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (u : MultisetPerm k ℓ) : ℕ :=
  (Finset.univ.filter fun j : Fin (k * ℓ) ↦
    j ≠ MultisetPerm.zeroFin hk hℓ ∧ u j ≠ MultisetPerm.canonicalWord k ℓ hℓ j).card

private lemma eq_canonicalWord_of_tailMismatchCard_eq_zero {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {u : MultisetPerm k ℓ} (h0 : tailMismatchCard hk hℓ u = 0) :
    u = MultisetPerm.canonicalWord k ℓ hℓ := by
  let z := MultisetPerm.zeroFin hk hℓ
  let c := MultisetPerm.canonicalWord k ℓ hℓ
  have htail : ∀ j : Fin (k * ℓ), j ≠ z → u j = c j := by
    intro j hjz
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun m : Fin (k * ℓ) ↦ m ≠ z ∧ u m ≠ c m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz, hne⟩
    have hpos : 0 < tailMismatchCard hk hℓ u := Finset.card_pos.mpr ⟨j, hmem⟩
    omega
  have huz : u z = c z := by
    by_contra hne
    have hsub :
        (Finset.univ.filter fun j ↦ u j = c z) ⊆
          (Finset.univ.filter fun j ↦ c j = c z).erase z := by
      intro j hj
      have huj : u j = c z := (Finset.mem_filter.mp hj).2
      have hjz : j ≠ z := fun h ↦ hne (h ▸ huj)
      exact Finset.mem_erase.mpr ⟨hjz, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (htail j hjz).symm.trans huj⟩⟩
    have hle := Finset.card_le_card hsub
    have hzcz : z ∈ Finset.univ.filter (fun j ↦ c j = c z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [Finset.card_erase_of_mem hzcz, MultisetPerm.card_filter_coe_eq u (c z),
      MultisetPerm.card_filter_coe_eq c (c z)] at hle
    omega
  refine MultisetPerm.ext fun j ↦ ?_
  by_cases hjz : j = z
  · exact hjz ▸ huz
  · exact htail j hjz

private lemma step_of_first_ne {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) {u : MultisetPerm k ℓ}
    (hne0 : u (MultisetPerm.zeroFin hk hℓ) ≠
      MultisetPerm.canonicalWord k ℓ hℓ (MultisetPerm.zeroFin hk hℓ)) :
    ∃ u' : MultisetPerm k ℓ, (starTranspositionGraph k ℓ).Adj u u' ∧
      tailMismatchCard hk hℓ u' < tailMismatchCard hk hℓ u := by
  let z := MultisetPerm.zeroFin hk hℓ
  let c := MultisetPerm.canonicalWord k ℓ hℓ
  let Su := Finset.univ.filter fun j ↦ u j = u z
  let Sc := Finset.univ.filter fun j ↦ c j = u z
  have hnot_sub : ¬ Sc ⊆ Su := by
    intro hsub
    have heq : Sc = Su := Finset.eq_of_subset_of_card_le hsub
      (by simp only [Su, Sc, MultisetPerm.card_filter_coe_eq, le_rfl])
    have hzSu : z ∈ Su := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [← heq] at hzSu
    exact hne0 (Finset.mem_filter.mp hzSu).2.symm
  obtain ⟨i, hiSc, hiSu⟩ := Finset.not_subset.mp hnot_sub
  have hci : c i = u z := (Finset.mem_filter.mp hiSc).2
  have hui : u z ≠ u i := fun h ↦ hiSu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
  have hiz : i ≠ z := fun h ↦ hne0 (by rw [← hci, h])
  refine ⟨u.swapZero hk hℓ i, starTranspositionGraph_adj_swapZero hk hℓ u hui, ?_⟩
  let B := Finset.univ.filter fun j : Fin (k * ℓ) ↦ j ≠ z ∧ u j ≠ c j
  let B' := Finset.univ.filter fun j : Fin (k * ℓ) ↦ j ≠ z ∧ u.swapZero hk hℓ i j ≠ c j
  have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiz, by rw [hci]; exact hui.symm⟩
  have hB'sub : B' ⊆ B.erase i := by
    intro j hj
    obtain ⟨_, hjz, hjne⟩ := Finset.mem_filter.mp hj
    have hji : j ≠ i := fun h ↦ by
      subst h
      rw [MultisetPerm.swapZero_apply_self hk hℓ u j, hci] at hjne
      exact hjne rfl
    rw [MultisetPerm.swapZero_apply_of_ne hk hℓ u hjz hji] at hjne
    exact Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz, hjne⟩⟩
  calc
    tailMismatchCard hk hℓ (u.swapZero hk hℓ i) = B'.card := rfl
    _ ≤ (B.erase i).card := Finset.card_le_card hB'sub
    _ < B.card := Finset.card_erase_lt_of_mem hiB
    _ = tailMismatchCard hk hℓ u := rfl

private lemma step_of_first_eq {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) {u : MultisetPerm k ℓ}
    (heq0 : u (MultisetPerm.zeroFin hk hℓ) =
      MultisetPerm.canonicalWord k ℓ hℓ (MultisetPerm.zeroFin hk hℓ))
    (hpos_bad : 0 < tailMismatchCard hk hℓ u) :
    ∃ u₁ : MultisetPerm k ℓ, (starTranspositionGraph k ℓ).Adj u u₁ ∧
      u₁ (MultisetPerm.zeroFin hk hℓ) ≠
        MultisetPerm.canonicalWord k ℓ hℓ (MultisetPerm.zeroFin hk hℓ) ∧
      tailMismatchCard hk hℓ u₁ ≤ tailMismatchCard hk hℓ u := by
  let z := MultisetPerm.zeroFin hk hℓ
  let c := MultisetPerm.canonicalWord k ℓ hℓ
  have hne_uc : u ≠ c := fun h ↦ by
    subst h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos_bad
    exact (Finset.mem_filter.mp hj).2.2 rfl
  have hexists : ∃ p : Fin (k * ℓ), u p ≠ c p ∧ u z ≠ u p := by
    by_contra! hall
    have hsub : (Finset.univ.filter fun j ↦ c j = u z) ⊆
        (Finset.univ.filter fun j ↦ u j = u z) := by
      intro j hj
      have hcj : c j = u z := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases huj : u j = c j
      · exact huj.trans hcj
      · exact (hall j huj).symm
    have heqS := Finset.eq_of_subset_of_card_le hsub
      (by simp only [MultisetPerm.card_filter_coe_eq, le_rfl])
    apply hne_uc
    refine MultisetPerm.ext fun j ↦ ?_
    by_contra huj
    have huzj : u j = u z := (hall j huj).symm
    have hmem : j ∈ Finset.univ.filter (fun m ↦ u m = u z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huzj⟩
    rw [← heqS] at hmem
    exact huj (huzj.trans (Finset.mem_filter.mp hmem).2.symm)
  obtain ⟨p, hup_ne_cp, huz_ne_up⟩ := hexists
  refine ⟨u.swapZero hk hℓ p, starTranspositionGraph_adj_swapZero hk hℓ u huz_ne_up, ?_, ?_⟩
  · rw [MultisetPerm.swapZero_apply_zeroFin hk hℓ u p, ← heq0]
    exact huz_ne_up.symm
  · refine Finset.card_le_card fun j hj ↦ ?_
    obtain ⟨_, hjz, hjne⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz, ?_⟩
    by_cases hjp : j = p
    · exact hjp ▸ hup_ne_cp
    · rwa [MultisetPerm.swapZero_apply_of_ne hk hℓ u hjz hjp] at hjne

private lemma reachable_canonicalWord_of_le {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    ∀ n (u : MultisetPerm k ℓ), tailMismatchCard hk hℓ u ≤ n →
      (starTranspositionGraph k ℓ).Reachable u (MultisetPerm.canonicalWord k ℓ hℓ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hle
    by_cases hzero : tailMismatchCard hk hℓ u = 0
    · rw [eq_canonicalWord_of_tailMismatchCard_eq_zero hk hℓ hzero]
    · have hpos : 0 < tailMismatchCard hk hℓ u := Nat.pos_of_ne_zero hzero
      by_cases h0 : u (MultisetPerm.zeroFin hk hℓ) =
          MultisetPerm.canonicalWord k ℓ hℓ (MultisetPerm.zeroFin hk hℓ)
      · obtain ⟨u₁, hadj₁, hne₁, hle₁⟩ := step_of_first_eq hk hℓ h0 hpos
        obtain ⟨u₂, hadj₂, hlt₂⟩ := step_of_first_ne hk hℓ hne₁
        have hlt_n : tailMismatchCard hk hℓ u₂ < n := lt_of_lt_of_le (lt_of_lt_of_le hlt₂ hle₁) hle
        exact hadj₁.reachable.trans
          (hadj₂.reachable.trans (ih (tailMismatchCard hk hℓ u₂) hlt_n u₂ le_rfl))
      · obtain ⟨u₁, hadj₁, hlt₁⟩ := step_of_first_ne hk hℓ h0
        have hlt_n : tailMismatchCard hk hℓ u₁ < n := lt_of_lt_of_le hlt₁ hle
        exact hadj₁.reachable.trans (ih (tailMismatchCard hk hℓ u₁) hlt_n u₁ le_rfl)

/-- For `0 < k` and `0 < ℓ`, the multiset star transposition graph `starTranspositionGraph k ℓ` is
connected. -/
theorem connected_starTranspositionGraph {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (starTranspositionGraph k ℓ).Connected :=
  (connected_iff_exists_forall_reachable (starTranspositionGraph k ℓ)).mpr
    ⟨MultisetPerm.canonicalWord k ℓ hℓ,
      fun u ↦ (reachable_canonicalWord_of_le hk hℓ (tailMismatchCard hk hℓ u) u le_rfl).symm⟩

/-- Viewing a `1`-set permutation `w : MultisetPerm k 1` on `Fin k` defines a bijection. -/
theorem multisetPerm_one_bijective {k : ℕ} (w : MultisetPerm k 1) :
    Function.Bijective
      (fun i : Fin k ↦ w ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one k).symm⟩) := by
  have hsurj : Function.Surjective
      (fun i : Fin k ↦ w ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one k).symm⟩) := by
    intro c
    have hcard : (Finset.univ.filter fun j ↦ w j = c).card = 1 := w.card_filter_eq c
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (by omega : 0 < (Finset.univ.filter fun j ↦ w j = c).card)
    exact ⟨⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.mul_one k)⟩, (Finset.mem_filter.mp hj).2⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- When `ℓ = 1` and `0 < k`, `starTranspositionGraph k 1` is isomorphic to the right-multiplication
Cayley graph on `Equiv.Perm (Fin k)` generated by the star transpositions `(0 i)` (`i ≠ 0`). -/
noncomputable def starTranspositionOneEquivCayley {k : ℕ} (hk : 0 < k) :
    starTranspositionGraph k 1 ≃g
      SimpleGraph.mulCayley
        {σ : Equiv.Perm (Fin k) | ∃ i : Fin k, i ≠ ⟨0, hk⟩ ∧ σ = Equiv.swap ⟨0, hk⟩ i} where
  toFun u :=
    Equiv.ofBijective
      (fun i : Fin k ↦ u ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one k).symm⟩)
      (multisetPerm_one_bijective u)
  invFun σ :=
    { toFun := fun j ↦ σ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.mul_one k)⟩
      card_filter_eq := fun c ↦ by
        have heq : (Finset.univ.filter fun j : Fin (k * 1) ↦
            σ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.mul_one k)⟩ = c) =
            {⟨(σ.symm c).val, Nat.lt_of_lt_of_eq (σ.symm c).isLt (Nat.mul_one k).symm⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            have h' : (⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.mul_one k)⟩ : Fin k) = σ.symm c :=
              σ.eq_symm_apply.mpr h
            exact Fin.ext (by simpa using congrArg Fin.val h')
          · rintro rfl
            exact σ.apply_symm_apply c
        rw [heq, Finset.card_singleton] }
  left_inv u := by
    refine MultisetPerm.ext fun j ↦ ?_
    exact Equiv.ofBijective_apply _ _ (⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.mul_one k)⟩ : Fin k)
  right_inv σ := by
    refine Equiv.Perm.ext fun i ↦ ?_
    exact Equiv.ofBijective_apply _ _ i
  map_rel_iff' {u v} := by
    let φ : MultisetPerm k 1 → Equiv.Perm (Fin k) :=
      fun w ↦ Equiv.ofBijective
        (fun i : Fin k ↦ w ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one k).symm⟩)
        (multisetPerm_one_bijective w)
    have hφ_apply : ∀ (w : MultisetPerm k 1) (i : Fin k),
        φ w i = w ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one k).symm⟩ :=
      fun _ _ ↦ Equiv.ofBijective_apply _ _ _
    have hφ_inj : Function.Injective φ := fun w₁ w₂ h ↦ by
      refine MultisetPerm.ext fun j ↦ ?_
      have hj := Equiv.Perm.ext_iff.mp h ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.mul_one k)⟩
      simpa [hφ_apply] using hj
    let z1 := MultisetPerm.zeroFin hk Nat.one_pos
    have hz1 : z1 = ⟨0, Nat.lt_of_lt_of_eq hk (Nat.mul_one k).symm⟩ :=
      Fin.ext (MultisetPerm.val_zeroFin hk Nat.one_pos)
    have hmul_eq : ∀ (i : Fin k),
        φ u * Equiv.swap ⟨0, hk⟩ i =
          φ (u.swapZero hk Nat.one_pos
            ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one k).symm⟩) := by
      intro i
      let i1 : Fin (k * 1) := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one k).symm⟩
      refine Equiv.Perm.ext fun j ↦ ?_
      rw [Equiv.Perm.mul_apply, hφ_apply, hφ_apply, MultisetPerm.swapZero_apply]
      congr 1
      by_cases hj0 : j = ⟨0, hk⟩
      · subst hj0
        rw [Equiv.swap_apply_left, ← hz1, Equiv.swap_apply_left]
      · by_cases hji : j = i
        · subst hji
          change (⟨(Equiv.swap ⟨0, hk⟩ j j).val, _⟩ : Fin (k * 1)) =
            Equiv.swap z1 i1 i1
          rw [Equiv.swap_apply_right, Equiv.swap_apply_right, hz1]
        · have hj0' : (⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.mul_one k).symm⟩ : Fin (k * 1)) ≠
              z1 := by
            intro h
            apply hj0
            refine Fin.ext ?_
            have hval := congrArg Fin.val h
            simpa [z1, MultisetPerm.val_zeroFin] using hval
          have hji' : (⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.mul_one k).symm⟩ : Fin (k * 1)) ≠
              i1 := by
            intro h
            apply hji
            refine Fin.ext ?_
            have hval := congrArg Fin.val h
            simpa [i1] using hval
          rw [Equiv.swap_apply_of_ne_of_ne hj0 hji, Equiv.swap_apply_of_ne_of_ne hj0' hji']
    change (mulCayley _).Adj (φ u) (φ v) ↔
      (starTranspositionGraph k 1).Adj u v
    rw [mulCayley_adj', starTranspositionGraph_adj_iff hk Nat.one_pos]
    constructor
    · rintro ⟨_, _, ⟨i, hi0, rfl⟩, hmul⟩
      have hmul' : φ v = φ u * Equiv.swap ⟨0, hk⟩ i := by
        rcases hmul with h | h
        · exact h.symm
        · rw [h, mul_assoc, Equiv.swap_mul_self, mul_one]
      refine ⟨⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one k).symm⟩, ?_, ?_, ?_⟩
      · intro h
        exact hi0 (Fin.ext (by simpa [MultisetPerm.val_zeroFin] using congrArg Fin.val h))
      · intro heq
        have hφeq : φ u ⟨0, hk⟩ = φ u i := by
          rw [hφ_apply, hφ_apply, ← hz1]
          exact heq
        exact hi0 ((φ u).injective hφeq.symm)
      · exact hφ_inj (hmul'.trans (hmul_eq i))
    · rintro ⟨i1, hi1z, hne, rfl⟩
      let i : Fin k := ⟨i1.val, Nat.lt_of_lt_of_eq i1.isLt (Nat.mul_one k)⟩
      have hi0 : i ≠ ⟨0, hk⟩ := fun h ↦
        hi1z (Fin.ext (by simpa [i, MultisetPerm.val_zeroFin] using congrArg Fin.val h))
      refine ⟨fun heq ↦ MultisetPerm.swapZero_ne_self_of_ne hk Nat.one_pos hne.symm
        (hφ_inj heq.symm), Equiv.swap ⟨0, hk⟩ i, ⟨i, hi0, rfl⟩, Or.inl (hmul_eq i)⟩

@[simp]
theorem starTranspositionOneEquivCayley_apply {k : ℕ} (hk : 0 < k) (u : MultisetPerm k 1)
    (i : Fin k) :
    starTranspositionOneEquivCayley hk u i =
      u ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one k).symm⟩ := by
  simp [starTranspositionOneEquivCayley]

@[simp]
theorem starTranspositionOneEquivCayley_symm_apply {k : ℕ} (hk : 0 < k)
    (σ : Equiv.Perm (Fin k)) (j : Fin (k * 1)) :
    (starTranspositionOneEquivCayley hk).symm σ j =
      σ ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (Nat.mul_one k)⟩ := rfl

end SymmetriesAndConnectivity

end Papers.arxiv_2602_09965
