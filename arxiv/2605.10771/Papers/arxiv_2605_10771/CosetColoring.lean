module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zixiang Xu,
"A solution to a strengthened conjecture of Bukh, van Hintum and Keevash on additive bases",
arXiv:2605.10771 (v1), https://arxiv.org/abs/2605.10771. Original paper copyright (c) 2026
Zixiang Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv_2605_10771/README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Coset Coloring Lower Bounds over $\mathbb{F}_2^n$

This module formalizes the $\mathbb{F}_2^n$ quotient-space and abelian-group coset-folding
lower bounds from Zixiang Xu, *A solution to a strengthened conjecture of Bukh, van Hintum and
Keevash on additive bases* (`arXiv:2605.10771v1`). Given subsets $X \subseteq C$ of an abelian
group $\Gamma$ whose difference set $X - C$ covers the $\binom{n}{2}$ pairwise sums of the
standard basis inside a subgroup $K \cong \mathbb{F}_2^n$, if $|X| \le n - u$ with $u \le n$,
then $|C| \ge n + \binom{u}{2}$, and this bound is attained whenever $u < n$.

## Main declarations

- **Pairwise sums of standard basis vectors in $\mathbb{F}_2^n$**:
  - `ZMod.f2PairwiseSums`, `ZMod.f2PairwiseSums_def`, `ZMod.mem_f2PairwiseSums`.
  - `ZMod.f2PairwiseSums_finite`, `ZMod.zero_notMem_f2PairwiseSums`,
    `ZMod.f2PairwiseSums_nonempty`, `ZMod.ncard_f2PairwiseSums`.
- **Quotient projection and $\mathbb{F}_2^n$ covering bound**:
  - `ZMod.image_mkQ_f2PairwiseSums_subset`.
  - `ZMod.encard_ge_of_f2PairwiseSums_subset_sub`.
  - `ZMod.exists_f2PairwiseSums_subset_sub_encard_eq`.
- **Coset folding in general abelian groups and tightness**:
  - `AddSubgroup.exists_subset_and_encard_le_and_subset_sub`.
  - `AddSubgroup.encard_ge_of_pairwiseSums_subset_sub`.
  - `AddSubgroup.card_ge_of_pairwiseSums_subset_sub`.
  - `AddSubgroup.exists_pairwiseSums_subset_sub_encard_eq`.
  - `AddSubgroup.exists_disjoint_coset_pairwiseSums_subset_sub_zmod_four`.

## Source correspondence

Coverage of `arXiv:2605.10771v1`, Section 2 (`lines 298–465`):
- Pairwise-sum set $D_n \subseteq \mathbb{F}_2^n$ (`lines 302–304`):
  `ZMod.f2PairwiseSums`, `ZMod.ncard_f2PairwiseSums`.
- Claim 2.3 (`\label{claim:containmentRho}`, `lines 335–356`):
  `ZMod.image_mkQ_f2PairwiseSums_subset`.
- Special case $X, C \subseteq \mathbb{F}_2^n$ of Lemma 2.2 (`lines 316–389`):
  `ZMod.encard_ge_of_f2PairwiseSums_subset_sub`.
- Claim 2.4 (`\label{claim:DXC}`, `lines 390–448`):
  `AddSubgroup.exists_subset_and_encard_le_and_subset_sub`.
- Lemma 2.2 (`\label{lem:coset}`, `lines 300–313` and `449–464`):
  `AddSubgroup.encard_ge_of_pairwiseSums_subset_sub`,
  `AddSubgroup.card_ge_of_pairwiseSums_subset_sub`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2605_10771

namespace ZMod

/-- The set of pairwise sums of distinct standard basis vectors in `Fin n → ZMod 2`,
consisting of all vectors `Pi.single i 1 + Pi.single j 1` with `i < j`. -/
def f2PairwiseSums (n : ℕ) : Set (Fin n → ZMod 2) :=
  {v | ∃ i j : Fin n, i < j ∧ v = Pi.single i 1 + Pi.single j 1}

/-- Explicit set-builder unfolding of `ZMod.f2PairwiseSums`. -/
theorem f2PairwiseSums_def (n : ℕ) :
    f2PairwiseSums n = {v | ∃ i j : Fin n, i < j ∧ v = Pi.single i 1 + Pi.single j 1} :=
  rfl

@[simp, grind =]
theorem mem_f2PairwiseSums {n : ℕ} {v : Fin n → ZMod 2} :
    v ∈ f2PairwiseSums n ↔ ∃ i j : Fin n, i < j ∧ v = Pi.single i 1 + Pi.single j 1 :=
  Iff.rfl

/-- For any `n : ℕ`, the set `ZMod.f2PairwiseSums n` is finite. -/
theorem f2PairwiseSums_finite {n : ℕ} : (f2PairwiseSums n).Finite :=
  Set.toFinite _

/-- The zero vector in `Fin n → ZMod 2` is not a sum of two distinct standard basis vectors. -/
theorem zero_notMem_f2PairwiseSums {n : ℕ} : (0 : Fin n → ZMod 2) ∉ f2PairwiseSums n := by
  rintro ⟨i, j, hij, h0⟩
  have hi := congr_fun h0 i
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hij.ne] at hi

/-- Whenever `2 ≤ n`, the pairwise-sum set `ZMod.f2PairwiseSums n` is nonempty. -/
theorem f2PairwiseSums_nonempty {n : ℕ} (hn : 2 ≤ n) : (f2PairwiseSums n).Nonempty := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i < j := by simp [Fin.lt_def, i, j]
  exact ⟨Pi.single i 1 + Pi.single j 1, i, j, hij, rfl⟩

private lemma piSingle_add_piSingle_mem_f2PairwiseSums {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Pi.single i 1 + Pi.single j 1 ∈ f2PairwiseSums n := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, j, hlt, rfl⟩
  · exact ⟨j, i, hgt, add_comm _ _⟩

private lemma sum_finset_injective_of_linearIndependent {s : ℕ} {Q : Type*}
    [AddCommGroup Q] [Module (ZMod 2) Q] {v : Fin s → Q}
    (hv : LinearIndependent (ZMod 2) v) :
    Function.Injective (fun S : Finset (Fin s) ↦ ∑ a ∈ S, v a) := by
  intro S₁ S₂ hsum
  let g : Finset (Fin s) → Fin s → ZMod 2 := fun S a ↦ if a ∈ S then 1 else 0
  have hg_sum : ∀ S : Finset (Fin s), ∑ a : Fin s, g S a • v a = ∑ a ∈ S, v a := by
    intro S
    have hite : (fun a : Fin s ↦ g S a • v a) = fun a : Fin s ↦ if a ∈ S then v a else 0 := by
      ext a
      by_cases ha : a ∈ S <;> simp [g, ha]
    rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  have hsub : ∑ a : Fin s, (g S₁ a - g S₂ a) • v a = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hg_sum, hsum, sub_self]
  have hlin := Fintype.linearIndependent_iff.mp hv (fun a ↦ g S₁ a - g S₂ a) hsub
  ext a
  have ha : g S₁ a = g S₂ a := sub_eq_zero.mp (hlin a)
  by_cases h1 : a ∈ S₁ <;> by_cases h2 : a ∈ S₂ <;> simp [g, h1, h2] at ha ⊢

private lemma linearIndependent_piSingle_one (n : ℕ) :
    LinearIndependent (ZMod 2) (fun i : Fin n ↦ Pi.single i (1 : ZMod 2)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simpa [Pi.single_apply] using congr_fun hg i

/-- The cardinality of `ZMod.f2PairwiseSums n` is `n.choose 2`. -/
theorem ncard_f2PairwiseSums {n : ℕ} : (f2PairwiseSums n).ncard = n.choose 2 := by
  classical
  let φ : Finset (Fin n) → (Fin n → ZMod 2) := fun S ↦ ∑ i ∈ S, Pi.single i 1
  have hφ_inj : Function.Injective φ :=
    sum_finset_injective_of_linearIndependent (linearIndependent_piSingle_one n)
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have himg : ((P.image φ : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)) =
      f2PairwiseSums n := by
    ext v
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, P, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, mem_f2PairwiseSums]
    constructor
    · rintro ⟨S, hcard, rfl⟩
      rcases Finset.card_eq_two.mp hcard with ⟨i, j, hij, rfl⟩
      dsimp only [φ]
      rw [Finset.sum_pair hij]
      exact piSingle_add_piSingle_mem_f2PairwiseSums hij
    · rintro ⟨i, j, hij, rfl⟩
      refine ⟨{i, j}, Finset.card_pair hij.ne, ?_⟩
      simp [φ, Finset.sum_pair hij.ne]
  rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ hφ_inj]
  simp [P, Finset.card_powersetCard]

private lemma zmod2_neg_eq_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    -x = x := by
  have hadd : x + x = 0 := by
    calc
      x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
      _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
      _ = 0 := by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h11, zero_smul]
  exact neg_eq_iff_add_eq_zero.mpr hadd

/-- For any $\mathbb{F}_2$-subspace `W` of `Fin n → ZMod 2` containing `X`, if `X - C` covers
`ZMod.f2PairwiseSums n`, then the quotient image `W.mkQ '' ZMod.f2PairwiseSums n` is contained
in `W.mkQ '' C`. -/
theorem image_mkQ_f2PairwiseSums_subset {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) {X C : Set (Fin n → ZMod 2)}
    (hXW : X ⊆ (W : Set (Fin n → ZMod 2)))
    (hcov : ZMod.f2PairwiseSums n ⊆ X - C) :
    W.mkQ '' ZMod.f2PairwiseSums n ⊆ W.mkQ '' C := by
  rintro _ ⟨d, hd, rfl⟩
  rcases Set.mem_sub.mp (hcov hd) with ⟨x, hx, c, hc, rfl⟩
  have hx0 : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (hXW hx)
  refine ⟨c, hc, ?_⟩
  rw [map_sub, hx0, zero_sub, zmod2_neg_eq_self]

private lemma choose_two_le_ncard_image_mkQ_diff_zero {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ W)).choose 2 ≤
      ((W.mkQ '' f2PairwiseSums n) \ {0}).ncard := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := (Fin n → ZMod 2) ⧸ W
  let s := Module.finrank (ZMod 2) Q
  let e_vec : Fin n → Q := fun i ↦ W.mkQ (Pi.single i 1)
  have hspan_top : Submodule.span (ZMod 2) (Set.range e_vec) = ⊤ := by
    have h1 : Set.range e_vec = W.mkQ '' Set.range (fun i : Fin n ↦ Pi.single i (1 : ZMod 2)) := by
      ext y
      simp [e_vec]
    rw [h1, ← Submodule.map_span]
    have hbasis : Submodule.span (ZMod 2)
        (Set.range (fun i : Fin n ↦ Pi.single i (1 : ZMod 2))) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ZMod 2) := by
        ext j
        simp [Pi.single_apply]
      rw [hv]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ (v i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [hbasis, Submodule.map_top, Submodule.range_mkQ]
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent (ZMod 2) (Set.range e_vec)
  rw [hspan_top] at hb_span
  let _ : Fintype b := Fintype.ofFinite b
  let B : Module.Basis b (ZMod 2) Q := Module.Basis.mk hb_li (by rw [Subtype.range_coe, hb_span])
  have hcard_b : Fintype.card b = s := (Module.finrank_eq_card_basis B).symm
  let eqv : Fin s ≃ b := (Fintype.equivFinOfCardEq hcard_b).symm
  have hidx_ex : ∀ a : Fin s, ∃ i : Fin n, e_vec i = (eqv a : Q) := fun a ↦ hb_sub (eqv a).2
  let idx : Fin s → Fin n := fun a ↦ (hidx_ex a).choose
  have hidx_eq : ∀ a : Fin s, e_vec (idx a) = (eqv a : Q) := fun a ↦ (hidx_ex a).choose_spec
  have hidx_inj : Function.Injective idx := by
    intro a₁ a₂ h
    have heq : (eqv a₁ : Q) = (eqv a₂ : Q) := by rw [← hidx_eq a₁, ← hidx_eq a₂, h]
    exact eqv.injective (Subtype.ext heq)
  let v : Fin s → Q := fun a ↦ e_vec (idx a)
  have hv_eq : v = ((↑) : b → Q) ∘ eqv := funext hidx_eq
  have hv_li : LinearIndependent (ZMod 2) v := by
    rw [hv_eq]
    exact hb_li.comp eqv eqv.injective
  let ψ : Finset (Fin s) → Q := fun S ↦ ∑ a ∈ S, v a
  have hψ_inj : Function.Injective ψ := sum_finset_injective_of_linearIndependent hv_li
  let P : Finset (Finset (Fin s)) := (Finset.univ : Finset (Fin s)).powersetCard 2
  have hsub_set : ((P.image ψ : Finset Q) : Set Q) ⊆ (W.mkQ '' f2PairwiseSums n) \ {0} := by
    rintro y hy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, P, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hy
    rcases hy with ⟨S, hScard, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases Finset.card_eq_two.mp hScard with ⟨a, c, hac, rfl⟩
      have hsum : ψ {a, c} = W.mkQ (Pi.single (idx a) 1 + Pi.single (idx c) 1) := by
        simp [ψ, Finset.sum_pair hac, v, e_vec, map_add]
      rw [hsum]
      exact ⟨_, piSingle_add_piSingle_mem_f2PairwiseSums (hidx_inj.ne hac), rfl⟩
    · intro h0
      have hemp : ψ S = ψ ∅ := by simpa [ψ] using h0
      have hS0 : S = ∅ := hψ_inj hemp
      simp [hS0] at hScard
  calc
    s.choose 2 = ((P.image ψ : Finset Q) : Set Q).ncard := by
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hψ_inj]
      simp [P, Finset.card_powersetCard]
    _ ≤ ((W.mkQ '' f2PairwiseSums n) \ {0}).ncard :=
      Set.ncard_le_ncard hsub_set (Set.toFinite _)

/-- If `2 ≤ n`, `u ≤ n`, and subsets `X ⊆ C` of `Fin n → ZMod 2` satisfy `X.encard ≤ n - u`
and `ZMod.f2PairwiseSums n ⊆ X - C`, then `n + u.choose 2 ≤ C.encard`. -/
theorem encard_ge_of_f2PairwiseSums_subset_sub {n u : ℕ}
    (hn : 2 ≤ n) (hu : u ≤ n) {X C : Set (Fin n → ZMod 2)}
    (hXC : X ⊆ C) (hX : X.encard ≤ ↑(n - u))
    (hcov : ZMod.f2PairwiseSums n ⊆ X - C) :
    ↑(n + u.choose 2) ≤ C.encard := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨d₀, hd₀⟩ := f2PairwiseSums_nonempty hn
  rcases Set.mem_sub.mp (hcov hd₀) with ⟨x₀, hx₀, _, _, _⟩
  let X₀ : Set (Fin n → ZMod 2) := (· - x₀) '' X
  let C₀ : Set (Fin n → ZMod 2) := (· - x₀) '' C
  have h0X₀ : (0 : Fin n → ZMod 2) ∈ X₀ := ⟨x₀, hx₀, sub_self x₀⟩
  have hX₀C₀ : X₀ ⊆ C₀ := Set.image_mono hXC
  have hX₀_ncard : X₀.ncard = X.ncard := Set.ncard_image_of_injective X sub_left_injective
  have hC₀_ncard : C₀.ncard = C.ncard := Set.ncard_image_of_injective C sub_left_injective
  have hcov₀ : f2PairwiseSums n ⊆ X₀ - C₀ := by
    intro d hd
    rcases Set.mem_sub.mp (hcov hd) with ⟨x, hx, c, hc, rfl⟩
    exact ⟨x - x₀, ⟨x, hx, rfl⟩, c - x₀, ⟨c, hc, rfl⟩, sub_sub_sub_cancel_right x c x₀⟩
  have hX_ncard : X.ncard ≤ n - u := by
    have henc : (↑X.ncard : ℕ∞) ≤ ↑(n - u) := by
      rwa [(Set.toFinite X).cast_ncard_eq]
    exact Nat.cast_le.mp henc
  let m := X₀.ncard
  have hm_pos : 1 ≤ m := Set.ncard_pos (Set.toFinite X₀) |>.mpr ⟨0, h0X₀⟩
  have hm_le : m ≤ n - u := by omega
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) X₀
  have hspan_diff : Submodule.span (ZMod 2) (X₀ \ {0}) = W := by
    apply le_antisymm (Submodule.span_mono Set.sdiff_subset)
    rw [Submodule.span_le]
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      exact zero_mem _
    · exact Submodule.subset_span ⟨hx, hx0⟩
  have hdimW : Module.finrank (ZMod 2) W ≤ m - 1 := by
    calc
      Module.finrank (ZMod 2) W =
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (X₀ \ {0})) := by rw [hspan_diff]
      _ ≤ (X₀ \ {0}).ncard := finrank_span_le_ncard (X₀ \ {0}) (Set.toFinite _)
      _ = m - 1 := Set.ncard_sdiff_singleton_of_mem h0X₀
  let s := Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ W)
  have hs_add : s + Module.finrank (ZMod 2) W = n := by
    simpa [s] using Submodule.finrank_quotient_add_finrank W
  have hs_ge : n - m + 1 ≤ s := by omega
  have himg_cov : W.mkQ '' f2PairwiseSums n ⊆ W.mkQ '' C₀ :=
    image_mkQ_f2PairwiseSums_subset W Submodule.subset_span hcov₀
  have hdiff_sub : (W.mkQ '' f2PairwiseSums n) \ {0} ⊆
      W.mkQ '' (C₀ \ (W : Set (Fin n → ZMod 2))) := by
    rintro y ⟨⟨d, hd, rfl⟩, hy0⟩
    rcases himg_cov ⟨d, hd, rfl⟩ with ⟨c, hc, hceq⟩
    refine ⟨c, ⟨hc, ?_⟩, hceq⟩
    intro hcW
    apply hy0
    rw [← hceq]
    exact (Submodule.Quotient.mk_eq_zero W).mpr hcW
  have hs_choose : s.choose 2 ≤ (C₀ \ (W : Set (Fin n → ZMod 2))).ncard := by
    calc
      s.choose 2 ≤ ((W.mkQ '' f2PairwiseSums n) \ {0}).ncard :=
        choose_two_le_ncard_image_mkQ_diff_zero W
      _ ≤ (W.mkQ '' (C₀ \ (W : Set (Fin n → ZMod 2)))).ncard :=
        Set.ncard_le_ncard hdiff_sub (Set.toFinite _)
      _ ≤ (C₀ \ (W : Set (Fin n → ZMod 2))).ncard := Set.ncard_image_le (Set.toFinite _)
  have hinter_ge : m ≤ (C₀ ∩ (W : Set (Fin n → ZMod 2))).ncard :=
    Set.ncard_le_ncard (Set.subset_inter hX₀C₀ Submodule.subset_span) (Set.toFinite _)
  have hdisj_part : Disjoint (C₀ ∩ (W : Set (Fin n → ZMod 2)))
      (C₀ \ (W : Set (Fin n → ZMod 2))) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hC₀_part : C₀.ncard =
      (C₀ ∩ (W : Set (Fin n → ZMod 2))).ncard + (C₀ \ (W : Set (Fin n → ZMod 2))).ncard := by
    rw [← Set.ncard_union_eq hdisj_part (Set.toFinite _) (Set.toFinite _), Set.inter_union_sdiff]
  have hchoose_mono₁ : (n - m + 1).choose 2 ≤ s.choose 2 := Nat.choose_le_choose 2 hs_ge
  have hchoose_mono₂ : u.choose 2 ≤ (n - m).choose 2 := Nat.choose_le_choose 2 (by omega)
  have hpascal : (n - m + 1).choose 2 = (n - m) + (n - m).choose 2 := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ (n - m) 1
  have hC_ncard : n + u.choose 2 ≤ C.ncard := by omega
  rw [← (Set.toFinite C).cast_ncard_eq]
  exact Nat.cast_le.mpr hC_ncard

private def tightEmb {n u : ℕ} (hu : u < n) : Fin u ↪ Fin n :=
  ⟨fun a ↦ ⟨n - u + a.val, by omega⟩, fun a b h ↦ by
    ext
    have hv := congr_arg Fin.val h
    dsimp at hv
    omega⟩

@[simp]
private lemma tightEmb_val {n u : ℕ} (hu : u < n) (a : Fin u) :
    (tightEmb hu a).val = n - u + a.val :=
  rfl

private def tightLeftFinset (n u : ℕ) : Finset (Fin n → ZMod 2) :=
  (Finset.univ : Finset (Fin (n - u))).image
    (fun k ↦ Pi.single (Fin.castLE (Nat.sub_le n u) k) 1)

private def tightStdFinset (n : ℕ) : Finset (Fin n → ZMod 2) :=
  (Finset.univ : Finset (Fin n)).image (fun i ↦ Pi.single i 1)

private def tightTripleMap {n u : ℕ} (hu : u < n) (S : Finset (Fin u)) : Fin n → ZMod 2 :=
  Pi.single ⟨0, Nat.zero_lt_of_lt hu⟩ 1 + ∑ a ∈ S, Pi.single (tightEmb hu a) 1

private def tightExtraFinset {n u : ℕ} (hu : u < n) : Finset (Fin n → ZMod 2) :=
  ((Finset.univ : Finset (Fin u)).powersetCard 2).image (tightTripleMap hu)

private lemma single_one_injective (n : ℕ) :
    Function.Injective (fun i : Fin n ↦ (Pi.single i 1 : Fin n → ZMod 2)) := by
  intro i j h
  by_contra hne
  have hi := congr_fun h i
  dsimp only at hi
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hi
  exact one_ne_zero hi

private lemma tightTripleMap_injective {n u : ℕ} (hu : u < n) :
    Function.Injective (tightTripleMap hu) := by
  intro S₁ S₂ h
  have hli : LinearIndependent (ZMod 2)
      (fun a : Fin u ↦ (Pi.single (tightEmb hu a) 1 : Fin n → ZMod 2)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have heval := congr_fun hg (tightEmb hu a)
    simpa [Pi.single_apply, (tightEmb hu).injective.eq_iff] using heval
  exact sum_finset_injective_of_linearIndependent hli (add_left_cancel h)

private lemma disjoint_tightStdFinset_tightExtraFinset {n u : ℕ} (hu : u < n) :
    Disjoint (tightStdFinset n) (tightExtraFinset hu) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases Finset.mem_image.mp hv₁ with ⟨k, _, rfl⟩
  rcases Finset.mem_image.mp hv₂ with ⟨S, hSP, hfeq⟩
  have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hSP).2
  rcases Finset.card_eq_two.mp hScard with ⟨a, b, hab, rfl⟩
  let i₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hu⟩
  have hsum : tightTripleMap hu {a, b} =
      Pi.single i₀ 1 + Pi.single (tightEmb hu a) 1 + Pi.single (tightEmb hu b) 1 := by
    rw [tightTripleMap, Finset.sum_pair hab, add_assoc]
  rw [hsum] at hfeq
  have ha0 : tightEmb hu a ≠ i₀ := by
    intro h
    have hv := congr_arg Fin.val h
    rw [tightEmb_val] at hv
    dsimp [i₀] at hv
    omega
  have hb0 : tightEmb hu b ≠ i₀ := by
    intro h
    have hv := congr_arg Fin.val h
    rw [tightEmb_val] at hv
    dsimp [i₀] at hv
    omega
  have hab_emb : tightEmb hu a ≠ tightEmb hu b := (tightEmb hu).injective.ne hab
  have eval_a := congr_fun hfeq (tightEmb hu a)
  rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne ha0, Pi.single_eq_same,
    Pi.single_eq_of_ne hab_emb, zero_add, add_zero] at eval_a
  have hka : k = tightEmb hu a := by
    by_contra hne
    rw [Pi.single_eq_of_ne (Ne.symm hne)] at eval_a
    exact one_ne_zero eval_a
  have eval_b := congr_fun hfeq (tightEmb hu b)
  rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hb0, Pi.single_eq_of_ne hab_emb.symm,
    Pi.single_eq_same, zero_add, zero_add] at eval_b
  have hkb : k = tightEmb hu b := by
    by_contra hne
    rw [Pi.single_eq_of_ne (Ne.symm hne)] at eval_b
    exact one_ne_zero eval_b
  exact hab_emb (hka.symm.trans hkb)

/-- Sharpness of `ZMod.encard_ge_of_f2PairwiseSums_subset_sub`: for every `u < n`,
there exist subsets `X ⊆ C` of `Fin n → ZMod 2` with `X.encard = n - u`,
`ZMod.f2PairwiseSums n ⊆ X - C`, and `C.encard = n + u.choose 2`. -/
theorem exists_f2PairwiseSums_subset_sub_encard_eq {n u : ℕ} (hu : u < n) :
    ∃ X C : Set (Fin n → ZMod 2), X ⊆ C ∧ X.encard = ↑(n - u) ∧
      f2PairwiseSums n ⊆ X - C ∧ C.encard = ↑(n + u.choose 2) := by
  let C_fin := tightStdFinset n ∪ tightExtraFinset hu
  have hXC : (tightLeftFinset n u : Set (Fin n → ZMod 2)) ⊆ (C_fin : Set (Fin n → ZMod 2)) := by
    intro v hv
    rw [Finset.mem_coe, tightLeftFinset] at hv
    rw [Finset.mem_coe]
    rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hX_encard : (tightLeftFinset n u : Set (Fin n → ZMod 2)).encard = ↑(n - u) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    refine congr_arg Nat.cast ?_
    have hinj : Function.Injective
        (fun k : Fin (n - u) ↦ (Pi.single (Fin.castLE (Nat.sub_le n u) k) 1 : Fin n → ZMod 2)) :=
      fun _ _ h ↦ Fin.castLE_injective _ (single_one_injective n h)
    rw [tightLeftFinset, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hC_encard : (C_fin : Set (Fin n → ZMod 2)).encard = ↑(n + u.choose 2) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    refine congr_arg Nat.cast ?_
    rw [Finset.card_union_of_disjoint (disjoint_tightStdFinset_tightExtraFinset hu),
      tightStdFinset, Finset.card_image_of_injective _ (single_one_injective n), Finset.card_fin,
      tightExtraFinset, Finset.card_image_of_injective _ (tightTripleMap_injective hu),
      Finset.card_powersetCard, Finset.card_fin]
  have hcov : f2PairwiseSums n ⊆
      (tightLeftFinset n u : Set (Fin n → ZMod 2)) - (C_fin : Set (Fin n → ZMod 2)) := by
    rintro _ ⟨i, j, hij, rfl⟩
    by_cases hi : i.val < n - u
    · have hiX : Pi.single i (1 : ZMod 2) ∈ (tightLeftFinset n u : Set (Fin n → ZMod 2)) := by
        rw [Finset.mem_coe, tightLeftFinset]
        refine Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
        exact congr_arg (fun t ↦ Pi.single t 1) (Fin.ext rfl)
      have hjC : Pi.single j (1 : ZMod 2) ∈ (C_fin : Set (Fin n → ZMod 2)) := by
        rw [Finset.mem_coe]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      refine ⟨Pi.single i 1, hiX, Pi.single j 1, hjC, ?_⟩
      dsimp only
      rw [sub_eq_add_neg, zmod2_neg_eq_self]
    · push Not at hi
      let i₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hu⟩
      let a : Fin u := ⟨i.val - (n - u), by omega⟩
      let b : Fin u := ⟨j.val - (n - u), by omega⟩
      have hab : a ≠ b := by
        intro h
        have hv := congr_arg Fin.val h
        dsimp [a, b] at hv
        omega
      have hemba : tightEmb hu a = i := by ext; rw [tightEmb_val]; dsimp [a]; omega
      have hembb : tightEmb hu b = j := by ext; rw [tightEmb_val]; dsimp [b]; omega
      have hi₀X : Pi.single i₀ (1 : ZMod 2) ∈ (tightLeftFinset n u : Set (Fin n → ZMod 2)) := by
        rw [Finset.mem_coe, tightLeftFinset]
        refine Finset.mem_image.mpr ⟨⟨0, Nat.sub_pos_of_lt hu⟩, Finset.mem_univ _, ?_⟩
        exact congr_arg (fun t ↦ Pi.single t 1) (Fin.ext rfl)
      have hmemC : tightTripleMap hu {a, b} ∈ (C_fin : Set (Fin n → ZMod 2)) := by
        rw [Finset.mem_coe]
        apply Finset.mem_union_right
        rw [tightExtraFinset]
        refine Finset.mem_image.mpr ⟨{a, b}, ?_, rfl⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩
      refine ⟨Pi.single i₀ 1, hi₀X, tightTripleMap hu {a, b}, hmemC, ?_⟩
      have hφab : tightTripleMap hu {a, b} =
          Pi.single i₀ 1 + (Pi.single i 1 + Pi.single j 1) := by
        rw [tightTripleMap, Finset.sum_pair hab, hemba, hembb]
      dsimp only
      rw [hφab, sub_eq_add_neg, zmod2_neg_eq_self, ← add_assoc]
      have hself :
          (Pi.single i₀ 1 : Fin n → ZMod 2) + (Pi.single i₀ 1 : Fin n → ZMod 2) = 0 :=
        neg_eq_iff_add_eq_zero.mp (zmod2_neg_eq_self (Pi.single i₀ 1 : Fin n → ZMod 2))
      rw [hself, zero_add]
  exact ⟨tightLeftFinset n u, C_fin, hXC, hX_encard, hcov, hC_encard⟩

end ZMod

namespace AddSubgroup

/-- Coset-folding reduction in an abelian group: if `D ⊆ K`, `X ⊆ C`, and `D ⊆ X - C`,
translating each `K`-coset meeting `X` back into `K` produces subsets `X' ⊆ C' ⊆ K`
with `X'.encard ≤ X.encard`, `C'.encard ≤ C.encard`, and `D ⊆ X' - C'`. -/
theorem exists_subset_and_encard_le_and_subset_sub
    {Γ : Type*} [AddCommGroup Γ] (K : AddSubgroup Γ) {X C D : Set Γ}
    (hD : D ⊆ (K : Set Γ)) (hXC : X ⊆ C) (hcov : D ⊆ X - C) :
    ∃ X' C' : Set Γ, X' ⊆ C' ∧ C' ⊆ (K : Set Γ) ∧
      X'.encard ≤ X.encard ∧ C'.encard ≤ C.encard ∧ D ⊆ X' - C' := by
  classical
  let q : Γ →+ Γ ⧸ K := QuotientAddGroup.mk' K
  let rep : Γ ⧸ K → Γ := fun α ↦ if h : ∃ x ∈ X, q x = α then h.choose else 0
  let f : Γ → Γ := fun y ↦ y - rep (q y)
  let S : Set Γ := {c ∈ C | ∃ x ∈ X, q x = q c}
  refine ⟨f '' X, f '' S, ?_, ?_, Set.encard_image_le f X,
    (Set.encard_image_le f S).trans (Set.encard_le_encard fun _ h ↦ h.1), ?_⟩
  · exact Set.image_mono fun x hx ↦ ⟨hXC hx, x, hx, rfl⟩
  · rintro _ ⟨c, ⟨_, h⟩, rfl⟩
    have hrep : rep (q c) = h.choose := by simp [rep, h]
    have hqeq : q h.choose = q c := h.choose_spec.2
    have hker : c - rep (q c) ∈ q.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hrep, hqeq, sub_self]
    rwa [QuotientAddGroup.ker_mk' K] at hker
  · intro d hd
    rcases Set.mem_sub.mp (hcov hd) with ⟨x, hx, c, hc, rfl⟩
    have hxcK : x - c ∈ q.ker := by
      rw [QuotientAddGroup.ker_mk' K]
      exact hD hd
    have hqxc : q x = q c := sub_eq_zero.mp (by rwa [← map_sub])
    refine ⟨f x, ⟨x, hx, rfl⟩, f c, ⟨c, ⟨hc, x, hx, hqxc⟩, rfl⟩, ?_⟩
    dsimp [f]
    rw [hqxc, sub_sub_sub_cancel_right]

/-- In any abelian group `Γ` containing a subgroup `K` isomorphic to `Fin n → ZMod 2` via `e`,
if `2 ≤ n`, `u ≤ n`, `X ⊆ C`, `X.encard ≤ n - u`, and `X - C` covers all pairwise sums
`e (Pi.single i 1 + Pi.single j 1)` for `i < j`, then `n + u.choose 2 ≤ C.encard`. -/
theorem encard_ge_of_pairwiseSums_subset_sub
    {Γ : Type*} [AddCommGroup Γ] (K : AddSubgroup Γ)
    {n u : ℕ} (e : (Fin n → ZMod 2) ≃+ K)
    (hn : 2 ≤ n) (hu : u ≤ n)
    {X C : Set Γ} (hXC : X ⊆ C) (hX : X.encard ≤ ↑(n - u))
    (hcov : {γ : Γ | ∃ i j : Fin n, i < j ∧
      γ = (e (Pi.single i 1 + Pi.single j 1) : Γ)} ⊆ X - C) :
    ↑(n + u.choose 2) ≤ C.encard := by
  let D : Set Γ :=
    {γ : Γ | ∃ i j : Fin n, i < j ∧ γ = (e (Pi.single i 1 + Pi.single j 1) : Γ)}
  have hD : D ⊆ (K : Set Γ) := by
    rintro _ ⟨i, j, _, rfl⟩
    exact (e (Pi.single i 1 + Pi.single j 1)).2
  obtain ⟨X', C', hX'C', hC'K, hX'le, hC'le, hcov'⟩ :=
    exists_subset_and_encard_le_and_subset_sub K hD hXC hcov
  let ι : (Fin n → ZMod 2) → Γ := fun v ↦ (e v : Γ)
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp e.injective
  let X₀ : Set (Fin n → ZMod 2) := ι ⁻¹' X'
  let C₀ : Set (Fin n → ZMod 2) := ι ⁻¹' C'
  have hrange : (K : Set Γ) ⊆ Set.range ι := by
    intro γ hγ
    exact ⟨e.symm ⟨γ, hγ⟩, by simp [ι]⟩
  have himgX₀ : ι '' X₀ = X' := Set.image_preimage_eq_iff.mpr (hX'C'.trans (hC'K.trans hrange))
  have himgC₀ : ι '' C₀ = C' := Set.image_preimage_eq_iff.mpr (hC'K.trans hrange)
  have hX₀_encard : X₀.encard ≤ ↑(n - u) := by
    calc
      X₀.encard = (ι '' X₀).encard := (hι_inj.encard_image X₀).symm
      _ = X'.encard := by rw [himgX₀]
      _ ≤ X.encard := hX'le
      _ ≤ ↑(n - u) := hX
  have hcov₀ : ZMod.f2PairwiseSums n ⊆ X₀ - C₀ := by
    rintro _ ⟨i, j, hij, rfl⟩
    have hmemD : ι (Pi.single i 1 + Pi.single j 1) ∈ D := ⟨i, j, hij, rfl⟩
    rcases Set.mem_sub.mp (hcov' hmemD) with ⟨x', hx', c', hc', hsub⟩
    let x₀ : Fin n → ZMod 2 := e.symm ⟨x', hC'K (hX'C' hx')⟩
    let c₀ : Fin n → ZMod 2 := e.symm ⟨c', hC'K hc'⟩
    have hx₀ : ι x₀ = x' := by simp [ι, x₀]
    have hc₀ : ι c₀ = c' := by simp [ι, c₀]
    refine ⟨x₀, by simpa [X₀, hx₀] using hx', c₀, by simpa [C₀, hc₀] using hc', ?_⟩
    apply hι_inj
    have hι_sub : ι (x₀ - c₀) = ι x₀ - ι c₀ := by simp [ι, map_sub]
    rw [hι_sub, hx₀, hc₀, hsub]
  have hC₀_ge : ↑(n + u.choose 2) ≤ C₀.encard :=
    ZMod.encard_ge_of_f2PairwiseSums_subset_sub hn hu (Set.preimage_mono hX'C') hX₀_encard hcov₀
  calc
    ↑(n + u.choose 2) ≤ C₀.encard := hC₀_ge
    _ = (ι '' C₀).encard := (hι_inj.encard_image C₀).symm
    _ = C'.encard := by rw [himgC₀]
    _ ≤ C.encard := hC'le

/-- Finite-set version of `AddSubgroup.encard_ge_of_pairwiseSums_subset_sub`: for `X C : Finset Γ`
with `X ⊆ C`, `X.card ≤ n - u`, and `(X : Set Γ) - (C : Set Γ)` covering all pairwise sums
in `K ≅ Fin n → ZMod 2`, one has `n + u.choose 2 ≤ C.card`. -/
theorem card_ge_of_pairwiseSums_subset_sub
    {Γ : Type*} [AddCommGroup Γ] (K : AddSubgroup Γ)
    {n u : ℕ} (e : (Fin n → ZMod 2) ≃+ K)
    (hn : 2 ≤ n) (hu : u ≤ n)
    {X C : Finset Γ} (hXC : X ⊆ C) (hX : X.card ≤ n - u)
    (hcov : {γ : Γ | ∃ i j : Fin n, i < j ∧
      γ = (e (Pi.single i 1 + Pi.single j 1) : Γ)} ⊆ (X : Set Γ) - (C : Set Γ)) :
    n + u.choose 2 ≤ C.card := by
  have hX_enc : (X : Set Γ).encard ≤ ↑(n - u) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr hX
  have hC_enc : ↑(n + u.choose 2) ≤ (C : Set Γ).encard :=
    encard_ge_of_pairwiseSums_subset_sub K e hn hu (Finset.coe_subset.mpr hXC) hX_enc hcov
  rw [Set.encard_coe_eq_coe_finsetCard] at hC_enc
  exact Nat.cast_le.mp hC_enc

/-- Sharpness of `AddSubgroup.encard_ge_of_pairwiseSums_subset_sub`: for any subgroup `K ≤ Γ`
isomorphic to `Fin n → ZMod 2` via `e`, whenever `u < n`, the lower bound
`n + u.choose 2` is attained by subsets `X ⊆ C ⊆ K` with `X.encard = n - u`. -/
theorem exists_pairwiseSums_subset_sub_encard_eq
    {Γ : Type*} [AddCommGroup Γ] (K : AddSubgroup Γ)
    {n u : ℕ} (e : (Fin n → ZMod 2) ≃+ K) (hu : u < n) :
    ∃ X C : Set Γ, X ⊆ C ∧ X.encard = ↑(n - u) ∧
      {γ : Γ | ∃ i j : Fin n, i < j ∧
        γ = (e (Pi.single i 1 + Pi.single j 1) : Γ)} ⊆ X - C ∧
      C.encard = ↑(n + u.choose 2) := by
  obtain ⟨X₀, C₀, hXC₀, hX₀, hcov₀, hC₀⟩ :=
    ZMod.exists_f2PairwiseSums_subset_sub_encard_eq hu
  let ι : (Fin n → ZMod 2) → Γ := fun v ↦ (e v : Γ)
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp e.injective
  refine ⟨ι '' X₀, ι '' C₀, Set.image_mono hXC₀, ?_, ?_, ?_⟩
  · rw [hι_inj.encard_image, hX₀]
  · rintro _ ⟨i, j, hij, rfl⟩
    have hmem : Pi.single i 1 + Pi.single j 1 ∈ ZMod.f2PairwiseSums n := ⟨i, j, hij, rfl⟩
    rcases Set.mem_sub.mp (hcov₀ hmem) with ⟨x, hx, c, hc, hsub⟩
    refine ⟨ι x, ⟨x, hx, rfl⟩, ι c, ⟨c, hc, rfl⟩, ?_⟩
    have hι_sub : ι (x - c) = ι x - ι c := by simp [ι, map_sub]
    dsimp only
    rw [← hι_sub, hsub]
  · rw [hι_inj.encard_image, hC₀]

/-- Concrete non-degenerate coset tightness witness on `Fin 3 → ZMod 4` (`n = 3`, `u = 2`):
the proper $2$-torsion subgroup `K` is isomorphic to `Fin 3 → ZMod 2`, and there exist subsets
`X ⊆ C` lying in a non-identity coset (disjoint from `K`) satisfying `X.encard = 3 - 2 = 1`,
covering all $\binom{3}{2} = 3$ pairwise sums in `K`, and attaining `C.encard = 3 + 1 = 4`. -/
theorem exists_disjoint_coset_pairwiseSums_subset_sub_zmod_four :
    ∃ (K : AddSubgroup (Fin 3 → ZMod 4)) (e : (Fin 3 → ZMod 2) ≃+ K)
      (X C : Set (Fin 3 → ZMod 4)),
      K ≠ ⊤ ∧ Disjoint C (K : Set (Fin 3 → ZMod 4)) ∧ X ⊆ C ∧
      X.encard = ↑(3 - 2) ∧
      {γ : Fin 3 → ZMod 4 | ∃ i j : Fin 3, i < j ∧
        γ = (e (Pi.single i 1 + Pi.single j 1) : Fin 3 → ZMod 4)} ⊆ X - C ∧
      C.encard = ↑(3 + Nat.choose 2 2) := by
  let K : AddSubgroup (Fin 3 → ZMod 4) :=
    { carrier := {g | ∀ i : Fin 3, 2 • g i = 0}
      zero_mem' := fun _ ↦ smul_zero 2
      add_mem' := fun ha hb i ↦ by rw [Pi.add_apply, smul_add, ha i, hb i, add_zero]
      neg_mem' := fun ha i ↦ by rw [Pi.neg_apply, smul_neg, ha i, neg_zero] }
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hmem : (fun _ : Fin 3 ↦ (1 : ZMod 4)) ∈ K := htop ▸ AddSubgroup.mem_top _
    have h0 := hmem 0
    revert h0
    decide
  let toZ4 : ZMod 2 → ZMod 4 := fun x ↦ if x = 0 then 0 else 2
  have htoZ4_add : ∀ a b : ZMod 2, toZ4 (a + b) = toZ4 a + toZ4 b := by decide
  have htoZ4_two : ∀ a : ZMod 2, 2 • toZ4 a = 0 := by decide
  have htoZ4_inj : Function.Injective toZ4 := by decide
  have htoZ4_surj : ∀ y : ZMod 4, 2 • y = 0 → ∃ a : ZMod 2, toZ4 a = y := by decide
  let fwd : (Fin 3 → ZMod 2) → K := fun v ↦ ⟨fun i ↦ toZ4 (v i), fun i ↦ htoZ4_two (v i)⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨fun u v h ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · ext i
      exact htoZ4_inj (congr_fun (congr_arg Subtype.val h) i)
    · refine ⟨fun i ↦ (htoZ4_surj (g i) (hg i)).choose, Subtype.ext (funext fun i ↦ ?_)⟩
      exact (htoZ4_surj (g i) (hg i)).choose_spec
  let e : (Fin 3 → ZMod 2) ≃+ K := AddEquiv.ofBijective
    ({ toFun := fwd
       map_zero' := Subtype.ext (funext fun _ ↦ rfl)
       map_add' := fun u v ↦ Subtype.ext (funext fun i ↦ htoZ4_add (u i) (v i)) } :
      (Fin 3 → ZMod 2) →+ K)
    hbij
  let γ₀ : Fin 3 → ZMod 4 := fun _ ↦ 1
  let shift : (Fin 3 → ZMod 4) → (Fin 3 → ZMod 4) := fun g ↦ γ₀ + g
  have hshift_inj : Function.Injective shift := add_right_injective γ₀
  let X₁ : Set (Fin 3 → ZMod 4) := (fun v ↦ (e v : Fin 3 → ZMod 4)) '' {0}
  let C₁_base : Set (Fin 3 → ZMod 2) := insert 0 (ZMod.f2PairwiseSums 3)
  let C₁ : Set (Fin 3 → ZMod 4) := (fun v ↦ (e v : Fin 3 → ZMod 4)) '' C₁_base
  let X := shift '' X₁
  let C := shift '' C₁
  have hι_inj : Function.Injective (fun v : Fin 3 → ZMod 2 ↦ (e v : Fin 3 → ZMod 4)) :=
    Subtype.val_injective.comp e.injective
  refine ⟨K, e, X, C, hK_ne_top, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨v, _, rfl⟩, rfl⟩ hmemK
    have h0 := hmemK 0
    have hev := (e v).2 0
    have hγ₀ : 2 • γ₀ 0 = 0 := by
      have hsum : 2 • (γ₀ 0 + (e v : Fin 3 → ZMod 4) 0) = 0 := h0
      rw [smul_add, hev, add_zero] at hsum
      exact hsum
    revert hγ₀
    decide
  · exact Set.image_mono (Set.image_mono (Set.singleton_subset_iff.mpr (Set.mem_insert 0 _)))
  · rw [hshift_inj.encard_image, hι_inj.encard_image, Set.encard_singleton]
    rfl
  · rintro _ ⟨i, j, hij, rfl⟩
    let d : Fin 3 → ZMod 2 := Pi.single i 1 + Pi.single j 1
    have hd : d ∈ ZMod.f2PairwiseSums 3 := ⟨i, j, hij, rfl⟩
    refine ⟨shift (e 0), ⟨_, ⟨0, rfl, rfl⟩, rfl⟩,
      shift (e d), ⟨_, ⟨d, Set.mem_insert_of_mem 0 hd, rfl⟩, rfl⟩, ?_⟩
    have hdd : d + d = 0 := neg_eq_iff_add_eq_zero.mp (ZMod.zmod2_neg_eq_self d)
    have hed : (e d : Fin 3 → ZMod 4) + (e d : Fin 3 → ZMod 4) = 0 := by
      have h1 : e (d + d) = e d + e d := map_add e d d
      have h2 : (e (d + d) : Fin 3 → ZMod 4) = 0 := by simp [hdd]
      exact (congr_arg Subtype.val h1).symm.trans h2
    have hneg_ed : -(e d : Fin 3 → ZMod 4) = (e d : Fin 3 → ZMod 4) :=
      neg_eq_iff_add_eq_zero.mpr hed
    have he0 : (e 0 : Fin 3 → ZMod 4) = 0 := by simp
    dsimp [shift]
    rw [add_sub_add_left_eq_sub, he0, zero_sub, hneg_ed]
  · rw [hshift_inj.encard_image, hι_inj.encard_image, ← (Set.toFinite C₁_base).cast_ncard_eq]
    refine congr_arg Nat.cast ?_
    rw [Set.ncard_insert_of_notMem ZMod.zero_notMem_f2PairwiseSums (Set.toFinite _),
      ZMod.ncard_f2PairwiseSums]
    decide

end AddSubgroup

end Papers.arxiv_2605_10771
