module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyue Liu, Taihei Oki, Chao Xu, "Proximity
   Theorem and FPT Algorithm for Minimum Group-labeled Matroid Bases", arXiv:2610.32798,
   https://arxiv.org/abs/2610.32798v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32798.LightComponents
public import Papers.arxiv_2610_32798.SignatureEnum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# `q`-Step Group-Label Derivations, FPT Size Bounds, and Light-Component Reachability

This module formalizes `q`-step group-label derivations, their multiset cardinality and
fixed-parameter tractable (FPT) running-time bounds, recursion invocation counts, and the bridge
from walks and connected components of the light exchangeability graph `G^∘` to `q`-step
derivations in Section 4.3 of Siyue Liu, Taihei Oki, and Chao Xu, *Proximity Theorem and FPT
Algorithm for Minimum Group-labeled Matroid Bases* (`arXiv:2610.32798v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2610_32798.derivationSteps`,
  `Papers.arxiv_2610_32798.mem_derivationSteps_iff_exists_chain`,
  `Papers.arxiv_2610_32798.derivationSteps_mono_set`,
  `Papers.arxiv_2610_32798.derivationSteps_union`,
  `Papers.arxiv_2610_32798.derivationSteps_add`,
  `Papers.arxiv_2610_32798.subset_derivationSteps_of_mem`,
  `Papers.arxiv_2610_32798.derivationSteps_mono_steps`: `q`-step derivations of a seed label set
  `H ⊆ G` using signed shifts from `F - g₀`, equivalence with length-`q` step chains, set/union
  monotonicity, step additivity, and step monotonicity when `g₀ ∈ F`.
- `Papers.arxiv_2610_32798.derivationSteps_finite`,
  `Papers.arxiv_2610_32798.ncard_derivationSteps_le`,
  `Papers.arxiv_2610_32798.ncard_derivationSteps_le_pow`,
  `Papers.arxiv_2610_32798.ncard_derivationSteps_two_mul_le`,
  `Papers.arxiv_2610_32798.choose_sq_le_fpt_bound`,
  `Papers.arxiv_2610_32798.not_choose_sq_le_add_one_pow`,
  `Papers.arxiv_2610_32798.recursionInvocations`,
  `Papers.arxiv_2610_32798.recursionInvocations_eq_sum`,
  `Papers.arxiv_2610_32798.recursionInvocations_le`: finiteness, signed-multiset stars-and-bars
  cardinality bounds, FPT candidate-signature bounds, and the recursion-tree invocation bound
  `∑_{j=0}^k k! / j! ≤ 3 k!`.
- `Papers.arxiv_2610_32798.lightPair_sub_eq_sub_setSum`,
  `Papers.arxiv_2610_32798.lightPair_mem_derivationSteps_succ`,
  `Papers.arxiv_2610_32798.lightExchangeGraph_walk_mem_derivationSteps`,
  `Papers.arxiv_2610_32798.isLightComponent_labelImage_subset_derivationSteps`,
  `Papers.arxiv_2610_32798.isLightComponent_labelImage_subset_of_inter_or_incident`: label
  differences across non-avoiding light exchangeable pairs, walk propagation in `G^∘`, and
  spanning reachability across any light component `Z_k` in at most `Z_k.ncard - 1` steps.

## Source correspondence

In `main.tex` (Section 4.3, lines 1182, 1238–1240, 1399–1425,
1493–1510):

- `q`-step derivations and step monotonicity (lines 1182, 1239–1240): `derivationSteps`,
  `mem_derivationSteps_iff_exists_chain`, `derivationSteps_mono_set`, `derivationSteps_union`,
  `derivationSteps_add`, `subset_derivationSteps_of_mem`, `derivationSteps_mono_steps`.
- Walk and light-component label reachability in Lemma 23 (`\label{lem:fpt-complete}`, lines
  1238–1239, 1399–1425): `lightPair_sub_eq_sub_setSum`, `lightPair_mem_derivationSteps_succ`,
  `lightExchangeGraph_walk_mem_derivationSteps`,
  `isLightComponent_labelImage_subset_derivationSteps`,
  `isLightComponent_labelImage_subset_of_inter_or_incident`.
- Derivation cardinality, signature-enumeration bound, and recursion count in Theorem 17
  (`\label{thm:weighted-fpt}`, lines 1493–1510): `derivationSteps_finite`,
  `ncard_derivationSteps_le`, `ncard_derivationSteps_le_pow`, `ncard_derivationSteps_two_mul_le`,
  `choose_sq_le_fpt_bound`, `not_choose_sq_le_add_one_pow`, `recursionInvocations`,
  `recursionInvocations_eq_sum`, `recursionInvocations_le`.

## Formalization Notes

- Theorem 17 proof (compiled line 1502 of `arXiv:2610.32798v1`): the displayed chain writes
  `Nat.choose (|Λ_a| + |F|) |F| ^ 2 ≤ (|Λ_a| + |F| + 1) ^ |F| ≤ (2|F| + 2) ^ (4|F|) 2 ^ (8|F|^2)`,
  omitting the factor `2` in the middle exponent (`2|F|`); e.g. for `|F| = 1` and `|Λ_a| = 2`,
  `Nat.choose 3 1 ^ 2 = 9 > 4 = (2 + 1 + 1) ^ 1` (`not_choose_sq_le_add_one_pow`). Replacing the
  middle term by `(|Λ_a| + |F|) ^ (2|F|)` (or `(|Λ_a| + |F| + 1) ^ (2|F|)`) restores both
  inequalities (`choose_sq_le_fpt_bound`).
-/

@[expose] public section

open Set Function Matroid
open scoped BigOperators

namespace Papers.arxiv_2610_32798

/-! ### 1. `q`-Step Group-Label Derivations -/

/-- The `q`-step derivation of a seed label subset `H ⊆ G` with respect to forbidden set `F ⊆ G`
and reference base sum `g₀ : G`, consisting of elements reachable from `H` in `q` steps by
repeatedly adding or subtracting differences `f - g₀` with `f ∈ F`. -/
def derivationSteps {G : Type*} [AddCommGroup G] (F : Set G) (g₀ : G) : ℕ → Set G → Set G
  | 0, H => H
  | q + 1, H => {x : G | ∃ y ∈ derivationSteps F g₀ q H, ∃ f ∈ F,
      x = y + (f - g₀) ∨ x = y - (f - g₀)}

/-- Zero derivation steps leave the seed set `H` unchanged. -/
@[simp] theorem derivationSteps_zero {G : Type*} [AddCommGroup G] (F : Set G) (g₀ : G)
    (H : Set G) : derivationSteps F g₀ 0 H = H := rfl

/-- Unfolded `(q + 1)`-step recurrence for `derivationSteps`. -/
theorem derivationSteps_succ {G : Type*} [AddCommGroup G] (F : Set G) (g₀ : G) (q : ℕ)
    (H : Set G) :
    derivationSteps F g₀ (q + 1) H = {x : G | ∃ y ∈ derivationSteps F g₀ q H, ∃ f ∈ F,
      x = y + (f - g₀) ∨ x = y - (f - g₀)} := rfl

/-- Membership characterization for `0`-step derivations. -/
@[grind =] theorem mem_derivationSteps_zero_iff {G : Type*} [AddCommGroup G] {F : Set G}
    {g₀ : G} {H : Set G} {x : G} :
    x ∈ derivationSteps F g₀ 0 H ↔ x ∈ H := Iff.rfl

/-- Membership characterization for `(q + 1)`-step derivations. -/
@[simp, grind =] theorem mem_derivationSteps_succ_iff {G : Type*} [AddCommGroup G] {F : Set G}
    {g₀ : G} {q : ℕ} {H : Set G} {x : G} :
    x ∈ derivationSteps F g₀ (q + 1) H ↔
      ∃ y ∈ derivationSteps F g₀ q H, ∃ f ∈ F, x = y + (f - g₀) ∨ x = y - (f - g₀) := Iff.rfl

/-- Explicit sequence characterization of `derivationSteps`: `x ∈ derivationSteps F g₀ q H` if and
only if there exists a sequence `λ₀, λ₁, …, λ_q = x` in `G` with `λ₀ ∈ H` and each step satisfying
`λ_{i+1} = λ_i ± (f_i - g₀)` for some `f_i ∈ F`. -/
theorem mem_derivationSteps_iff_exists_chain {G : Type*} [AddCommGroup G] {F : Set G} {g₀ : G}
    {q : ℕ} {H : Set G} {x : G} :
    x ∈ derivationSteps F g₀ q H ↔
      ∃ seq : Fin (q + 1) → G, seq 0 ∈ H ∧ seq (Fin.last q) = x ∧
        ∀ i : Fin q, ∃ f ∈ F,
          seq i.succ = seq i.castSucc + (f - g₀) ∨
            seq i.succ = seq i.castSucc - (f - g₀) := by
  induction q generalizing x with
  | zero =>
    constructor
    · intro hx
      exact ⟨fun _ ↦ x, hx, rfl, fun i ↦ Fin.elim0 i⟩
    · rintro ⟨seq, h0, hlast, _⟩
      have h0_eq : (0 : Fin 1) = Fin.last 0 := rfl
      rw [← hlast, ← h0_eq]
      exact h0
  | succ q ih =>
    constructor
    · rintro ⟨y, hy, f, hf, hxy⟩
      obtain ⟨seq₀, h0, hlast, hstep⟩ := ih.mp hy
      refine ⟨Fin.snoc seq₀ x, ?_, by simp, ?_⟩
      · have hzero : (0 : Fin (q + 2)) = (0 : Fin (q + 1)).castSucc := rfl
        rw [hzero, Fin.snoc_castSucc]
        exact h0
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · refine ⟨f, hf, ?_⟩
          rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hlast]
          exact hxy
        · intro j
          obtain ⟨fj, hfj, hj_eq⟩ := hstep j
          refine ⟨fj, hfj, ?_⟩
          have hsucc_eq : j.castSucc.succ = j.succ.castSucc := by ext; rfl
          rw [hsucc_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hj_eq
    · rintro ⟨seq, h0, hlast, hstep⟩
      let seq₀ : Fin (q + 1) → G := fun i ↦ seq i.castSucc
      have hy : seq (Fin.last q).castSucc ∈ derivationSteps F g₀ q H := by
        refine ih.mpr ⟨seq₀, ?_, rfl, ?_⟩
        · change seq (0 : Fin (q + 1)).castSucc ∈ H
          exact h0
        · intro j
          obtain ⟨fj, hfj, hj_eq⟩ := hstep j.castSucc
          refine ⟨fj, hfj, ?_⟩
          have hsucc_eq : j.succ.castSucc = j.castSucc.succ := by ext; rfl
          change seq j.succ.castSucc = seq j.castSucc.castSucc + (fj - g₀) ∨
            seq j.succ.castSucc = seq j.castSucc.castSucc - (fj - g₀)
          rw [hsucc_eq]
          exact hj_eq
      obtain ⟨f, hf, hlast_step⟩ := hstep (Fin.last q)
      rw [Fin.succ_last, hlast] at hlast_step
      exact ⟨seq (Fin.last q).castSucc, hy, f, hf, hlast_step⟩

/-- Monotonicity of `derivationSteps` in the seed set `H`. -/
theorem derivationSteps_mono_set {G : Type*} [AddCommGroup G] {F : Set G} {g₀ : G} {q : ℕ}
    {H₁ H₂ : Set G} (h : H₁ ⊆ H₂) :
    derivationSteps F g₀ q H₁ ⊆ derivationSteps F g₀ q H₂ := by
  induction q with
  | zero => exact h
  | succ q ih =>
    rintro x ⟨y, hy, f, hf, hxy⟩
    exact ⟨y, ih hy, f, hf, hxy⟩

/-- `derivationSteps` distributes over binary unions of seed sets. -/
theorem derivationSteps_union {G : Type*} [AddCommGroup G] (F : Set G) (g₀ : G) (q : ℕ)
    (H₁ H₂ : Set G) :
    derivationSteps F g₀ q (H₁ ∪ H₂) =
      derivationSteps F g₀ q H₁ ∪ derivationSteps F g₀ q H₂ := by
  induction q with
  | zero => rfl
  | succ q ih =>
    ext x
    simp only [mem_derivationSteps_succ_iff, ih, mem_union]
    constructor
    · rintro ⟨y, hy₁ | hy₂, f, hf, hxy⟩
      · exact Or.inl ⟨y, hy₁, f, hf, hxy⟩
      · exact Or.inr ⟨y, hy₂, f, hf, hxy⟩
    · rintro (⟨y, hy₁, f, hf, hxy⟩ | ⟨y, hy₂, f, hf, hxy⟩)
      · exact ⟨y, Or.inl hy₁, f, hf, hxy⟩
      · exact ⟨y, Or.inr hy₂, f, hf, hxy⟩

/-- Composing `q₁` derivation steps followed by `q₂` derivation steps yields `q₁ + q₂` steps. -/
theorem derivationSteps_add {G : Type*} [AddCommGroup G] (F : Set G) (g₀ : G) (q₁ q₂ : ℕ)
    (H : Set G) :
    derivationSteps F g₀ (q₁ + q₂) H =
      derivationSteps F g₀ q₂ (derivationSteps F g₀ q₁ H) := by
  induction q₂ with
  | zero => rfl
  | succ q₂ ih =>
    rw [Nat.add_succ, derivationSteps_succ, derivationSteps_succ, ih]

/-- When `g₀ ∈ F`, `0 = g₀ - g₀` is a valid derivation step, so `H ⊆ derivationSteps F g₀ q H`
for every `q : ℕ`. -/
theorem subset_derivationSteps_of_mem {G : Type*} [AddCommGroup G] {F : Set G} {g₀ : G}
    (hg₀ : g₀ ∈ F) {q : ℕ} {H : Set G} :
    H ⊆ derivationSteps F g₀ q H := by
  induction q with
  | zero => exact Subset.rfl
  | succ q ih =>
    intro x hx
    exact ⟨x, ih hx, g₀, hg₀, Or.inl (by simp)⟩

/-- When `g₀ ∈ F`, `derivationSteps F g₀ q H` is monotone with respect to the step count `q`. -/
theorem derivationSteps_mono_steps {G : Type*} [AddCommGroup G] {F : Set G} {g₀ : G}
    (hg₀ : g₀ ∈ F) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {H : Set G} :
    derivationSteps F g₀ q₁ H ⊆ derivationSteps F g₀ q₂ H := by
  rw [← Nat.add_sub_of_le hq, derivationSteps_add]
  exact subset_derivationSteps_of_mem hg₀

/-! ### 2. Finiteness, Multiset Cardinality Bounds, and Recursion Invocations -/

/-- If `H` and `F` are finite subsets of `G`, then `derivationSteps F g₀ q H` is finite for every
`q : ℕ`. -/
theorem derivationSteps_finite {G : Type*} [AddCommGroup G] {F H : Set G} {g₀ : G} {q : ℕ}
    (hH : H.Finite) (hF : F.Finite) :
    (derivationSteps F g₀ q H).Finite := by
  induction q with
  | zero => exact hH
  | succ q ih =>
    let P := derivationSteps F g₀ q H ×ˢ F
    have hP : P.Finite := ih.prod hF
    have hsub : derivationSteps F g₀ (q + 1) H ⊆
        ((fun p : G × G ↦ p.1 + (p.2 - g₀)) '' P) ∪
          ((fun p : G × G ↦ p.1 - (p.2 - g₀)) '' P) := by
      rintro x ⟨y, hy, f, hf, rfl | rfl⟩
      · exact Or.inl ⟨(y, f), ⟨hy, hf⟩, rfl⟩
      · exact Or.inr ⟨(y, f), ⟨hy, hf⟩, rfl⟩
    exact ((hP.image _).union (hP.image _)).subset hsub

/-- Multiset stars-and-bars bound on the cardinality of a `q`-step derivation: every element of
`derivationSteps F g₀ q H` is the sum of an initial element of `H` and a multiset of `q` signed
shifts from `±(F - g₀)`, giving
`|(derivationSteps F g₀ q H)| ≤ |H| * Nat.choose (2 * |F| + q) q`. -/
theorem ncard_derivationSteps_le {G : Type*} [AddCommGroup G] {F H : Set G} {g₀ : G}
    (hH : H.Finite) (hF : F.Finite) (q : ℕ) :
    (derivationSteps F g₀ q H).ncard ≤ H.ncard * Nat.choose (2 * F.ncard + q) q := by
  classical
  let S_pm : Set G := ((fun f ↦ f - g₀) '' F) ∪ ((fun f ↦ -(f - g₀)) '' F)
  have hS_fin : S_pm.Finite := (hF.image _).union (hF.image _)
  have hS_ncard : S_pm.ncard ≤ 2 * F.ncard := by
    calc S_pm.ncard
        ≤ ((fun f ↦ f - g₀) '' F).ncard + ((fun f ↦ -(f - g₀)) '' F).ncard :=
            ncard_union_le _ _
      _ ≤ F.ncard + F.ncard := Nat.add_le_add (ncard_image_le hF) (ncard_image_le hF)
      _ = 2 * F.ncard := (two_mul F.ncard).symm
  let sH : Finset G := hH.toFinset
  let sS : Finset G := hS_fin.toFinset
  have hrep : ∀ (r : ℕ) {x : G}, x ∈ derivationSteps F g₀ r H →
      ∃ y ∈ sH, ∃ m : Sym ↑sS r, x = y + (m.1.map Subtype.val).sum := by
    intro r
    induction r with
    | zero =>
      intro x hx
      refine ⟨x, hH.mem_toFinset.mpr hx, Sym.nil, ?_⟩
      simp
    | succ r ih =>
      rintro x ⟨z, hz, f, hf, hxz⟩
      obtain ⟨y, hy, m, rfl⟩ := ih hz
      rcases hxz with rfl | rfl
      · have hs : f - g₀ ∈ sS := hS_fin.mem_toFinset.mpr (Or.inl ⟨f, hf, rfl⟩)
        refine ⟨y, hy, ⟨⟨f - g₀, hs⟩ ::ₘ m.1, by simp⟩, ?_⟩
        simp only [Multiset.map_cons, Multiset.sum_cons]
        abel
      · have hs : -(f - g₀) ∈ sS := hS_fin.mem_toFinset.mpr (Or.inr ⟨f, hf, rfl⟩)
        refine ⟨y, hy, ⟨⟨-(f - g₀), hs⟩ ::ₘ m.1, by simp⟩, ?_⟩
        simp only [Multiset.map_cons, Multiset.sum_cons]
        abel
  let T : Finset G :=
    (sH ×ˢ (Finset.univ : Finset (Sym ↑sS q))).image
      (fun p ↦ p.1 + (p.2.1.map Subtype.val).sum)
  have hsub : derivationSteps F g₀ q H ⊆ (T : Set G) := by
    intro x hx
    obtain ⟨y, hy, m, rfl⟩ := hrep q hx
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(y, m), Finset.mem_product.mpr ⟨hy, Finset.mem_univ m⟩, rfl⟩)
  have hcard_sS : Fintype.card ↑sS = S_pm.ncard := by
    rw [Fintype.card_coe, ← ncard_eq_toFinset_card S_pm hS_fin]
  have hchoose : Nat.choose (Fintype.card ↑sS + q - 1) q ≤
      Nat.choose (2 * F.ncard + q) q := by
    rw [hcard_sS]
    exact Nat.choose_le_choose q (by omega)
  calc (derivationSteps F g₀ q H).ncard
      ≤ (T : Set G).ncard := ncard_le_ncard hsub T.finite_toSet
    _ = T.card := ncard_coe_finset T
    _ ≤ (sH ×ˢ (Finset.univ : Finset (Sym ↑sS q))).card := Finset.card_image_le
    _ = sH.card * (Finset.univ : Finset (Sym ↑sS q)).card := Finset.card_product _ _
    _ = H.ncard * Fintype.card (Sym ↑sS q) := by
          rw [ncard_eq_toFinset_card H hH, Finset.card_univ]
    _ = H.ncard * Nat.choose (Fintype.card ↑sS + q - 1) q := by
          rw [Sym.card_sym_eq_choose]
    _ ≤ H.ncard * Nat.choose (2 * F.ncard + q) q := Nat.mul_le_mul_left _ hchoose

/-- Exponential bound `|(derivationSteps F g₀ q H)| ≤ |H| * 2 ^ (2 * |F| + q)` obtained from
`ncard_derivationSteps_le`. -/
theorem ncard_derivationSteps_le_pow {G : Type*} [AddCommGroup G] {F H : Set G} {g₀ : G}
    (hH : H.Finite) (hF : F.Finite) (q : ℕ) :
    (derivationSteps F g₀ q H).ncard ≤ H.ncard * 2 ^ (2 * F.ncard + q) :=
  (ncard_derivationSteps_le hH hF q).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow (2 * F.ncard + q) q))

/-- Size bound for `2 * |F|`-step derivations from a seed set `H` of size at most `2 * |F| ^ 2`:
`|(derivationSteps F g₀ (2 * |F|) H)| ≤ 2 * |F|^2 * Nat.choose (4 * |F|) (2 * |F|)` and
`|(derivationSteps F g₀ (2 * |F|) H)| ≤ 2 * |F|^2 * 2 ^ (4 * |F|)`. -/
theorem ncard_derivationSteps_two_mul_le {G : Type*} [AddCommGroup G] {F H : Set G} {g₀ : G}
    (hH : H.Finite) (hF : F.Finite) (hH_le : H.ncard ≤ 2 * F.ncard ^ 2) :
    (derivationSteps F g₀ (2 * F.ncard) H).ncard ≤
        2 * F.ncard ^ 2 * Nat.choose (2 * F.ncard + 2 * F.ncard) (2 * F.ncard) ∧
      (derivationSteps F g₀ (2 * F.ncard) H).ncard ≤
        2 * F.ncard ^ 2 * 2 ^ (4 * F.ncard) := by
  have h1 : (derivationSteps F g₀ (2 * F.ncard) H).ncard ≤
      2 * F.ncard ^ 2 * Nat.choose (2 * F.ncard + 2 * F.ncard) (2 * F.ncard) :=
    (ncard_derivationSteps_le hH hF (2 * F.ncard)).trans (Nat.mul_le_mul_right _ hH_le)
  refine ⟨h1, h1.trans ?_⟩
  have hpow : Nat.choose (2 * F.ncard + 2 * F.ncard) (2 * F.ncard) ≤ 2 ^ (4 * F.ncard) :=
    (Nat.choose_le_two_pow (2 * F.ncard + 2 * F.ncard) (2 * F.ncard)).trans_eq
      (congrArg (2 ^ ·) (by ring))
  exact Nat.mul_le_mul_left _ hpow

/-- Counterexample showing that `Nat.choose (m + k) k ^ 2` need not be bounded by
`(m + k + 1) ^ k` under `1 ≤ k` and `m ≤ 2 * k ^ 2 * 2 ^ (4 * k)`: at `m = 2` and `k = 1`,
`Nat.choose (2 + 1) 1 ^ 2 = 9 > 4 = (2 + 1 + 1) ^ 1`. -/
theorem not_choose_sq_le_add_one_pow :
    ¬ ∀ m k : ℕ, 1 ≤ k → m ≤ 2 * k ^ 2 * 2 ^ (4 * k) →
        Nat.choose (m + k) k ^ 2 ≤ (m + k + 1) ^ k := by
  intro h
  have h21 := h 2 1 (by decide) (by decide)
  revert h21
  decide

/-- Candidate-signature bound for `m ≤ 2 * k ^ 2 * 2 ^ (4 * k)`:
`Nat.choose (m + k) k ^ 2 ≤ (m + k) ^ (2 * k) ≤ (2 * k + 2) ^ (4 * k) * 2 ^ (8 * k ^ 2)`. -/
theorem choose_sq_le_fpt_bound {m k : ℕ} (hm : m ≤ 2 * k ^ 2 * 2 ^ (4 * k)) :
    Nat.choose (m + k) k ^ 2 ≤ (m + k) ^ (2 * k) ∧
      (m + k) ^ (2 * k) ≤ (2 * k + 2) ^ (4 * k) * 2 ^ (8 * k ^ 2) := by
  have h1 : Nat.choose (m + k) k ^ 2 ≤ (m + k) ^ (2 * k) := by
    calc Nat.choose (m + k) k ^ 2
        ≤ ((m + k) ^ k) ^ 2 := Nat.pow_le_pow_left (Nat.choose_le_pow (m + k) k) 2
      _ = (m + k) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
  refine ⟨h1, ?_⟩
  have h2pow_pos : 1 ≤ 2 ^ (4 * k) := Nat.one_le_two_pow
  have hbase : m + k ≤ (2 * k + 2) ^ 2 * 2 ^ (4 * k) := by
    have hk_le : k ≤ k * 2 ^ (4 * k) := by
      simpa using Nat.mul_le_mul_left k h2pow_pos
    have hquad : 2 * k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by
      have hexp : (2 * k + 2) ^ 2 = 4 * k ^ 2 + 8 * k + 4 := by ring
      omega
    calc m + k
        ≤ 2 * k ^ 2 * 2 ^ (4 * k) + k * 2 ^ (4 * k) := Nat.add_le_add hm hk_le
      _ = (2 * k ^ 2 + k) * 2 ^ (4 * k) := by ring
      _ ≤ (2 * k + 2) ^ 2 * 2 ^ (4 * k) := Nat.mul_le_mul_right _ hquad
  calc (m + k) ^ (2 * k)
      ≤ ((2 * k + 2) ^ 2 * 2 ^ (4 * k)) ^ (2 * k) := Nat.pow_le_pow_left hbase (2 * k)
    _ = ((2 * k + 2) ^ 2) ^ (2 * k) * (2 ^ (4 * k)) ^ (2 * k) := mul_pow _ _ _
    _ = (2 * k + 2) ^ (4 * k) * 2 ^ (8 * k ^ 2) := by
        rw [← pow_mul, ← pow_mul]
        have he1 : 2 * (2 * k) = 4 * k := by ring
        have he2 : 4 * k * (2 * k) = 8 * k ^ 2 := by ring
        rw [he1, he2]

/-- Maximum number of recursive invocations on a forbidden set of size `k`, satisfying
`T(0) = 1` and `T(k + 1) = 1 + (k + 1) * T(k)`. -/
def recursionInvocations : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + (k + 1) * recursionInvocations k

/-- At `k = 0`, `recursionInvocations 0 = 1`. -/
@[simp] theorem recursionInvocations_zero : recursionInvocations 0 = 1 := rfl

/-- Recurrence `recursionInvocations (k + 1) = 1 + (k + 1) * recursionInvocations k`. -/
@[simp] theorem recursionInvocations_succ (k : ℕ) :
    recursionInvocations (k + 1) = 1 + (k + 1) * recursionInvocations k := rfl

/-- Closed-form factorial sum `recursionInvocations k = ∑_{j=0}^k k! / j!`. -/
theorem recursionInvocations_eq_sum (k : ℕ) :
    recursionInvocations k = ∑ j ∈ Finset.range (k + 1), k.factorial / j.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : ∑ j ∈ Finset.range (k + 1), (k + 1).factorial / j.factorial =
        (k + 1) * ∑ j ∈ Finset.range (k + 1), k.factorial / j.factorial := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.factorial_succ, Nat.mul_div_assoc (k + 1) (Nat.factorial_dvd_factorial hj_le)]
    rw [recursionInvocations_succ, ih,
      Finset.sum_range_succ (fun j ↦ (k + 1).factorial / j.factorial) (k + 1),
      Nat.div_self (Nat.factorial_pos (k + 1)), hsum, add_comm 1]

private lemma recursionInvocations_add_one_le :
    ∀ k : ℕ, 1 ≤ k → recursionInvocations k + 1 ≤ 3 * k.factorial
  | 0, hk => absurd hk (by decide)
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := recursionInvocations_add_one_le (k + 1) (Nat.succ_pos k)
    have hmul : (k + 1 + 1) * (recursionInvocations (k + 1) + 1) ≤
        (k + 1 + 1) * (3 * (k + 1).factorial) := Nat.mul_le_mul_left (k + 1 + 1) ih
    rw [recursionInvocations_succ (k + 1), Nat.factorial_succ (k + 1)]
    have hring1 : (k + 1 + 1) * (recursionInvocations (k + 1) + 1) =
        (k + 1 + 1) * recursionInvocations (k + 1) + (k + 2) := by ring
    have hring2 : (k + 1 + 1) * (3 * (k + 1).factorial) =
        3 * ((k + 1 + 1) * (k + 1).factorial) := by ring
    omega

/-- Upper bound `recursionInvocations k ≤ 3 * k!` on the total number of recursive invocations. -/
theorem recursionInvocations_le (k : ℕ) :
    recursionInvocations k ≤ 3 * k.factorial := by
  cases k with
  | zero => decide
  | succ m =>
    have h := recursionInvocations_add_one_le (m + 1) (Nat.succ_pos m)
    omega

/-! ### 3. Light-Graph Walks and Component Reachability into `derivationSteps` -/

/-- If `(x, y)` is a light exchangeable pair for a base `A` of a finite matroid `M` and the single
exchange `insert y (A \ {x})` is not `F`-avoiding, then `ℓ y - ℓ x = f - setSum ℓ A` for some
`f ∈ F`. -/
theorem lightPair_sub_eq_sub_setSum {α G : Type*} [AddCommGroup G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} {Δ : ℝ} {F : Set G} {A : Set α} {x y : α}
    (hA : M.IsBase A) (hlp : IsLightExchangeablePair M c Δ A x y)
    (hnot : ¬ IsAvoidingBase M ℓ F (insert y (A \ {x}))) :
    ∃ f ∈ F, ℓ y - ℓ x = f - setSum ℓ A := by
  have hf : setSum ℓ (insert y (A \ {x})) ∈ F := by
    by_contra hmem
    exact hnot ⟨hlp.1.2.2, hmem⟩
  refine ⟨setSum ℓ (insert y (A \ {x})), hf, ?_⟩
  rw [setSum_insert_sdiff_singleton ℓ hA.finite hlp.1.1 hlp.1.2.1.2]
  abel

/-- One-step propagation across a light exchangeable pair (in either orientation): if every light
exchangeable pair produces a non-avoiding base and `ℓ u ∈ derivationSteps F (setSum ℓ A) q H`,
then `ℓ v ∈ derivationSteps F (setSum ℓ A) (q + 1) H`. -/
theorem lightPair_mem_derivationSteps_succ {α G : Type*} [AddCommGroup G] {M : Matroid α}
    [M.Finite] {ℓ : α → G} {c : α → ℝ} {Δ : ℝ} {F H : Set G} {A : Set α} {u v : α} {q : ℕ}
    (hA : M.IsBase A)
    (hall : ∀ x y, IsLightExchangeablePair M c Δ A x y →
      ¬ IsAvoidingBase M ℓ F (insert y (A \ {x})))
    (hpair : IsLightExchangeablePair M c Δ A u v ∨ IsLightExchangeablePair M c Δ A v u)
    (hu : ℓ u ∈ derivationSteps F (setSum ℓ A) q H) :
    ℓ v ∈ derivationSteps F (setSum ℓ A) (q + 1) H := by
  rcases hpair with hlp | hlp
  · obtain ⟨f, hf, hdiff⟩ := lightPair_sub_eq_sub_setSum hA hlp (hall u v hlp)
    refine ⟨ℓ u, hu, f, hf, Or.inl ?_⟩
    calc ℓ v = ℓ u + (ℓ v - ℓ u) := by abel
      _ = ℓ u + (f - setSum ℓ A) := by rw [hdiff]
  · obtain ⟨f, hf, hdiff⟩ := lightPair_sub_eq_sub_setSum hA hlp (hall v u hlp)
    refine ⟨ℓ u, hu, f, hf, Or.inr ?_⟩
    calc ℓ v = ℓ u - (ℓ u - ℓ v) := by abel
      _ = ℓ u - (f - setSum ℓ A) := by rw [hdiff]

/-- Walk propagation in `lightExchangeGraph`: if `w` is a walk from `u` to `v` in
`lightExchangeGraph M c Δ A B` and `ℓ u.1 ∈ derivationSteps F (setSum ℓ A) q₀ H`, then
`ℓ v.1 ∈ derivationSteps F (setSum ℓ A) (q₀ + w.length) H`. -/
theorem lightExchangeGraph_walk_mem_derivationSteps {α G : Type*} [AddCommGroup G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {c : α → ℝ} {Δ : ℝ} {F H : Set G}
    {A B : Set α} {q₀ : ℕ}
    (hA : M.IsBase A)
    (hall : ∀ x y, IsLightExchangeablePair M c Δ A x y →
      ¬ IsAvoidingBase M ℓ F (insert y (A \ {x})))
    {u v : ↑(symmDiff A B)} (w : (lightExchangeGraph M c Δ A B).Walk u v)
    (hu : ℓ u.1 ∈ derivationSteps F (setSum ℓ A) q₀ H) :
    ℓ v.1 ∈ derivationSteps F (setSum ℓ A) (q₀ + w.length) H := by
  induction w generalizing q₀ with
  | nil => simpa using hu
  | @cons u w₀ v hadj p ih =>
    have hw₀ : ℓ w₀.1 ∈ derivationSteps F (setSum ℓ A) (q₀ + 1) H :=
      lightPair_mem_derivationSteps_succ hA hall hadj hu
    have hv := ih hw₀
    simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm 1] using hv

private lemma walk_mem_support_reachable {V : Type*} {G₀ : SimpleGraph V} {u v w : V}
    (p : G₀.Walk u v) (hw : w ∈ p.support) : G₀.Reachable u w := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ SimpleGraph.Reachable.refl _
  | cons hadj p' ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable.trans (ih hw')

/-- Spanning reachability across a light component `Z_k` of `G^∘`: if `ρ ∈ Z_k` has label
`ℓ ρ ∈ derivationSteps F (setSum ℓ A) q₀ H`, `setSum ℓ A ∈ F`, every light exchangeable pair gives
a non-avoiding base, and `q₀ + (Z_k.ncard - 1) ≤ q`, then
`labelImage ℓ Z_k ⊆ derivationSteps F (setSum ℓ A) q H`. -/
theorem isLightComponent_labelImage_subset_derivationSteps {α G : Type*} [AddCommGroup G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {c : α → ℝ} {F H : Set G}
    {A B Z_k : Set α} {ρ : α} {q₀ q : ℕ}
    (hA : M.IsBase A) (hB : M.IsBase B) (hA_in_F : setSum ℓ A ∈ F)
    (hall : ∀ x y, IsLightExchangeablePair M c (setSum c B - setSum c A) A x y →
      ¬ IsAvoidingBase M ℓ F (insert y (A \ {x})))
    (hZ : IsLightComponent M c A B Z_k) (hρ : ρ ∈ Z_k)
    (hρ_mem : ℓ ρ ∈ derivationSteps F (setSum ℓ A) q₀ H)
    (hq : q₀ + (Z_k.ncard - 1) ≤ q) :
    labelImage ℓ Z_k ⊆ derivationSteps F (setSum ℓ A) q H := by
  classical
  have hZ_fin : Z_k.Finite := (hA.finite.symmDiff hB.finite).subset hZ.subset_symmDiff
  obtain ⟨u₀, hZ_eq⟩ := hZ
  have hρ' : ρ ∈ Subtype.val ''
      {v : ↑(symmDiff A B) |
        (lightExchangeGraph M c (setSum c B - setSum c A) A B).Reachable u₀ v} := hZ_eq ▸ hρ
  obtain ⟨uρ, huρ_reach, huρ_val⟩ := hρ'
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ∈ Subtype.val ''
      {v : ↑(symmDiff A B) |
        (lightExchangeGraph M c (setSum c B - setSum c A) A B).Reachable u₀ v} := hZ_eq ▸ hz
  obtain ⟨uz, huz_reach, huz_val⟩ := hz'
  obtain ⟨w⟩ := huρ_reach.symm.trans huz_reach
  let p := w.bypass
  have hp_nodup : (p.support.map Subtype.val).Nodup :=
    w.bypass_isPath.support_nodup.map Subtype.val_injective
  have hp_sub : ((p.support.map Subtype.val).toFinset : Set α) ⊆ Z_k := by
    intro x hx
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    rw [hZ_eq]
    exact ⟨v, huρ_reach.trans (walk_mem_support_reachable p hv), rfl⟩
  have hp_len_succ : p.length + 1 ≤ Z_k.ncard := by
    calc p.length + 1
        = p.support.length := p.length_support.symm
      _ = (p.support.map Subtype.val).length := (List.length_map _).symm
      _ = (p.support.map Subtype.val).toFinset.card :=
          (List.toFinset_card_of_nodup hp_nodup).symm
      _ = ((p.support.map Subtype.val).toFinset : Set α).ncard :=
          (ncard_coe_finset _).symm
      _ ≤ Z_k.ncard := ncard_le_ncard hp_sub hZ_fin
  have hwalk := lightExchangeGraph_walk_mem_derivationSteps hA hall p
    (huρ_val.symm ▸ hρ_mem)
  have huz_mem : ℓ uz.1 ∈ derivationSteps F (setSum ℓ A) q H :=
    derivationSteps_mono_steps hA_in_F (by omega : q₀ + p.length ≤ q) hwalk
  rwa [huz_val] at huz_mem

/-- If a light component `Z_k` of `G^∘` either intersects a set `K` or is joined to `K` by a light
exchangeable pair, then `labelImage ℓ Z_k ⊆ derivationSteps F (setSum ℓ A) q H` whenever
`labelImage ℓ K ⊆ H` and `Z_k.ncard ≤ q`. -/
theorem isLightComponent_labelImage_subset_of_inter_or_incident {α G : Type*} [AddCommGroup G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {c : α → ℝ} {F H : Set G}
    {A B K Z_k : Set α} {q : ℕ}
    (hA : M.IsBase A) (hB : M.IsBase B) (hA_in_F : setSum ℓ A ∈ F)
    (hall : ∀ x y, IsLightExchangeablePair M c (setSum c B - setSum c A) A x y →
      ¬ IsAvoidingBase M ℓ F (insert y (A \ {x})))
    (hZ : IsLightComponent M c A B Z_k) (hKH : labelImage ℓ K ⊆ H)
    (hconn : (Z_k ∩ K).Nonempty ∨
      ∃ z ∈ K, ∃ ρ ∈ Z_k,
        IsLightExchangeablePair M c (setSum c B - setSum c A) A z ρ ∨
          IsLightExchangeablePair M c (setSum c B - setSum c A) A ρ z)
    (hq : Z_k.ncard ≤ q) :
    labelImage ℓ Z_k ⊆ derivationSteps F (setSum ℓ A) q H := by
  rcases hconn with ⟨ρ, hρZ, hρK⟩ | ⟨z, hzK, ρ, hρZ, hpair⟩
  · have hρ_mem : ℓ ρ ∈ derivationSteps F (setSum ℓ A) 0 H := hKH ⟨ρ, hρK, rfl⟩
    exact isLightComponent_labelImage_subset_derivationSteps hA hB hA_in_F hall hZ hρZ hρ_mem
      (by omega)
  · have hz_mem : ℓ z ∈ derivationSteps F (setSum ℓ A) 0 H := hKH ⟨z, hzK, rfl⟩
    have hρ_mem : ℓ ρ ∈ derivationSteps F (setSum ℓ A) 1 H :=
      lightPair_mem_derivationSteps_succ hA hall hpair hz_mem
    have hZ_fin : Z_k.Finite := (hA.finite.symmDiff hB.finite).subset hZ.subset_symmDiff
    have hZ_pos : 1 ≤ Z_k.ncard := hZ.nonempty.ncard_pos hZ_fin
    exact isLightComponent_labelImage_subset_derivationSteps hA hB hA_in_F hall hZ hρZ hρ_mem
      (by omega)

end Papers.arxiv_2610_32798
