module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import Papers.arxiv_2608_13086.Basic
public import Papers.arxiv_2608_13086.CT2NotCT3
public import PaperLib.Topology.Metrizable.CardinalInvariants
public import PaperLib.Topology.Compactification.StoneCechChar
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.Topology.Metrizable.ProductWeight
import PaperLib.SetTheory.Cardinal.IndependentFamily
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Stone--Čech and Sequence Hyperfan Counterexamples ($CT_2$ but Not $CT_3$)

This module formalizes the Stone--Čech and sequence hyperfan examples from Section 5 of Yang and
Wu ("Axioms of Continuous Separation", §5, L946–997):

- The Comfort--Negrepontis weight-density strict inequality $d(\mathbb{N} \cup \{p\}) <
  w(\mathbb{N} \cup \{p\})$ for every $p \in \beta \mathbb{N} \setminus \mathbb{N}$, and the
  Pospíšil counting existence of $p \in \beta D \setminus D$ with $d(D \cup \{p\}) <
  w(D \cup \{p\})$ for every infinite discrete space $D$ (Lemma `Stone-compactification`).
- Both `Ultrafilter D` and `StoneCech D` formulations of Example
  `ex-one-pt-com-uncountable-discrete`: $D \cup \{p\}$ is $CT_2$ for every
  $p \in \beta D \setminus D$, yet there exists $p \in \beta D \setminus D$ such that
  $D \cup \{p\}$ is not $CT_3$.
- The sequence hyperfan `SeqHyperfan I` ($S_I = \bigoplus_{i \in I} S_i / \{x_{i,\infty}\}$),
  proving that for every infinite index type $I$, `SeqHyperfan I` is $CT_2$, satisfies
  $d(S_I) = |I| < w(S_I)$, and hence is not $CT_3$.

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - Lemma `Stone-compactification` (L949–952):
    `topologicalDensity_lt_topologicalWeight_ultrafilter_insert_nat`,
    `exists_ultrafilter_topologicalDensity_lt_topologicalWeight`,
    `topologicalDensity_lt_topologicalWeight_stoneCech_nat`,
    `exists_stoneCech_topologicalDensity_lt_topologicalWeight`.
  - Example `ex-one-pt-com-uncountable-discrete` (L954–997):
    `ct2Space_ultrafilter_union_singleton`, `exists_ultrafilter_not_ct3Space`,
    `ct2Space_stoneCech_union_singleton`, `exists_stoneCech_not_ct3Space`,
    `SeqHyperfan`, `SeqHyperfan.pt`, `SeqHyperfan.apex`, `seqHyperfan_isOpen_iff`,
    `ct2Space_seqHyperfan`, `topologicalDensity_seqHyperfan`,
    `card_lt_topologicalWeight_seqHyperfan`, `not_ct3Space_seqHyperfan`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Cardinal Filter Function Set TopologicalSpace Topology

universe u

/-! ### Comfort--Negrepontis Weight-Density Inequality (`Stone-compactification`) -/

section StoneCompactification

private lemma topologicalDensity_ultrafilter_insert_le {D : Type u} (p : Ultrafilter D) :
    topologicalDensity (insert p (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D)) ≤
      #D := by
  let X := (insert p (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D))
  let D₀ : Set X := {x : X | x.1 ∈ Set.range (pure : D → Ultrafilter D)}
  have hD₀_dense : Dense D₀ := by
    rw [dense_iff_inter_open]
    intro U hU ⟨⟨u, _⟩, huV⟩
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨_, hdV, d, rfl⟩ := denseRange_pure.inter_open_nonempty V hV_open ⟨u, huV⟩
    exact ⟨⟨pure d, Or.inr ⟨d, rfl⟩⟩, hdV, d, rfl⟩
  have hD₀_card : #D₀ ≤ #D := by
    let f : D → D₀ := fun d ↦ ⟨⟨pure d, Or.inr ⟨d, rfl⟩⟩, d, rfl⟩
    have hf : Function.Surjective f :=
      fun ⟨⟨_, _⟩, d, hd⟩ ↦ ⟨d, Subtype.ext (Subtype.ext hd)⟩
    exact Cardinal.mk_le_of_surjective hf
  exact (topologicalDensity_le_card_of_dense hD₀_dense).trans hD₀_card

private lemma exists_mem_nhds_ultrafilter_basis {D : Type u} (p : Ultrafilter D)
    {U : Set (insert p (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D))}
    (hU : IsOpen U) (hpU : ⟨p, Or.inl rfl⟩ ∈ U) :
    ∃ A : Set D, A ∈ p ∧ ∀ d ∈ A,
      (⟨pure d, Or.inr ⟨d, rfl⟩⟩ :
        (insert p (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D))) ∈ U := by
  obtain ⟨V, hV_open, hVU⟩ := isOpen_induced_iff.mp hU
  have hpV : p ∈ V := by simpa [← hVU] using hpU
  obtain ⟨W, ⟨A, rfl⟩, hpW, hWV⟩ :=
    ultrafilterBasis_is_basis.mem_nhds_iff.mp (hV_open.mem_nhds hpV)
  refine ⟨A, hpW, fun d hdA ↦ ?_⟩
  rw [← hVU]
  exact hWV (Ultrafilter.mem_pure.mpr hdA)

private lemma exists_gt_of_mem_free_ultrafilter {p : Ultrafilter ℕ}
    (hp : p ∉ Set.range (pure : ℕ → Ultrafilter ℕ)) {S : Set ℕ} (hS : S ∈ p) (M : ℕ) :
    ∃ n ∈ S, M < n := by
  have hS_inf : S.Infinite := by
    intro hfin
    obtain ⟨x, -, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem hfin hS
    exact hp ⟨x, rfl⟩
  obtain ⟨n, hnS, hn_not⟩ := (hS_inf.sdiff (Set.finite_le_nat M)).nonempty
  exact ⟨n, hnS, lt_of_not_ge hn_not⟩

/-- Lemma `Stone-compactification` (part 1, `Ultrafilter` form): for every non-principal
ultrafilter $p \in \beta\mathbb{N} \setminus \mathbb{N}$,
$d(\mathbb{N} \cup \{p\}) < w(\mathbb{N} \cup \{p\})$. -/
theorem topologicalDensity_lt_topologicalWeight_ultrafilter_insert_nat
    (p : Ultrafilter ℕ) (hp : p ∉ Set.range (pure : ℕ → Ultrafilter ℕ)) :
    topologicalDensity (insert p (Set.range (pure : ℕ → Ultrafilter ℕ)) : Set (Ultrafilter ℕ)) <
      topologicalWeight
        (insert p (Set.range (pure : ℕ → Ultrafilter ℕ)) : Set (Ultrafilter ℕ)) := by
  classical
  let X := (insert p (Set.range (pure : ℕ → Ultrafilter ℕ)) : Set (Ultrafilter ℕ))
  have hd_le : topologicalDensity X ≤ ℵ₀ := by
    simpa [Cardinal.mk_nat] using topologicalDensity_ultrafilter_insert_le p
  refine lt_of_le_of_lt hd_le ?_
  by_contra! hw_le
  obtain ⟨ℬ, hℬ_basis, hℬ_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  let x₀ : X := ⟨p, Or.inl rfl⟩
  let ℬ₀ : Set (Set X) := {B ∈ ℬ | x₀ ∈ B}
  have hℬ₀_cnt : ℬ₀.Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable]
    exact (Cardinal.mk_le_mk_of_subset (Set.sep_subset _ _)).trans (hℬ_card.trans_le hw_le)
  have hℬ₀_ne : ℬ₀.Nonempty := by
    obtain ⟨B, hB, hxB, _⟩ := hℬ_basis.mem_nhds_iff.mp (Filter.univ_mem : Set.univ ∈ 𝓝 x₀)
    exact ⟨B, hB, hxB⟩
  obtain ⟨U, hU_range⟩ := hℬ₀_cnt.exists_eq_range hℬ₀_ne
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦
    hℬ_basis.isOpen (hU_range ▸ Set.mem_range_self n : U n ∈ ℬ₀).1
  have hU_mem : ∀ n : ℕ, x₀ ∈ U n := fun n ↦
    (hU_range ▸ Set.mem_range_self n : U n ∈ ℬ₀).2
  choose A hAp hAU using fun n ↦
    exists_mem_nhds_ultrafilter_basis p (hU_open n) (hU_mem n)
  let B : ℕ → Set ℕ := fun n ↦ ⋂ k ∈ Finset.range (n + 1), A k
  have hBp : ∀ n, B n ∈ p := fun n ↦
    (Filter.biInter_mem (Finset.finite_toSet _)).mpr fun k _ ↦ hAp k
  have hB_sub : ∀ n, B n ⊆ A n := fun n _ hx ↦
    Set.mem_iInter₂.mp hx n (Finset.mem_range.mpr (Nat.lt_succ_self n))
  let f : ℕ → ℕ := Nat.rec
    (Classical.choose (exists_gt_of_mem_free_ultrafilter hp (hBp 0) 0))
    (fun m prev ↦ Classical.choose (exists_gt_of_mem_free_ultrafilter hp (hBp ((m + 1) / 2)) prev))
  have hf_strict : StrictMono f := strictMono_nat_of_lt_succ fun m ↦
    (Classical.choose_spec
      (exists_gt_of_mem_free_ultrafilter hp (hBp ((m + 1) / 2)) (f m))).2
  have hf_mem : ∀ m, f m ∈ B (m / 2) := fun m ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (exists_gt_of_mem_free_ultrafilter hp (hBp 0) 0)).1
    | succ m =>
      exact (Classical.choose_spec
        (exists_gt_of_mem_free_ultrafilter hp (hBp ((m + 1) / 2)) (f m))).1
  let S₀ : Set ℕ := Set.range (fun n : ℕ ↦ f (2 * n))
  let S₁ : Set ℕ := Set.range (fun n : ℕ ↦ f (2 * n + 1))
  have hdisj : Disjoint S₀ S₁ := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
    have hidx : 2 * m + 1 = 2 * n := hf_strict.injective hm
    omega
  have h_exists_T : ∃ (T : Set ℕ) (g : ℕ → ℕ),
      T ∈ p ∧ (∀ n, g n ∈ B n) ∧ (∀ n, g n ∉ T) := by
    by_cases hS₀ : S₀ ∈ p
    · refine ⟨S₁ᶜ, fun n ↦ f (2 * n + 1), ?_, fun n ↦ ?_, fun n hn ↦ hn ⟨n, rfl⟩⟩
      · exact Ultrafilter.compl_mem_iff_notMem.mpr fun hS₁ ↦
          p.empty_notMem (hdisj.inter_eq ▸ Filter.inter_mem hS₀ hS₁)
      · simpa [Nat.mul_add_div zero_lt_two] using hf_mem (2 * n + 1)
    · refine ⟨S₀ᶜ, fun n ↦ f (2 * n), Ultrafilter.compl_mem_iff_notMem.mpr hS₀,
        fun n ↦ ?_, fun n hn ↦ hn ⟨n, rfl⟩⟩
      simpa using hf_mem (2 * n)
  obtain ⟨T, g, hTp, hgB, hgT⟩ := h_exists_T
  let W : Set X := Subtype.val ⁻¹' {u : Ultrafilter ℕ | T ∈ u}
  have hW_open : IsOpen W := (ultrafilter_isOpen_basic T).preimage continuous_subtype_val
  obtain ⟨B_wit, hB_wit, hx₀B, hBW⟩ :=
    hℬ_basis.mem_nhds_iff.mp (hW_open.mem_nhds (show x₀ ∈ W from hTp))
  have hB₀ : B_wit ∈ ℬ₀ := ⟨hB_wit, hx₀B⟩
  rw [hU_range] at hB₀
  obtain ⟨n, rfl⟩ := hB₀
  exact hgT n (Ultrafilter.mem_pure.mp (hBW (hAU n (g n) (hB_sub n (hgB n)))))

/-- Lemma `Stone-compactification` (part 2, `Ultrafilter` form): for every infinite discrete
type $D$, there exists $p \in \beta D \setminus D$ with $d(D \cup \{p\}) < w(D \cup \{p\})$. -/
theorem exists_ultrafilter_topologicalDensity_lt_topologicalWeight (D : Type u) [Infinite D] :
    ∃ p : Ultrafilter D, p ∉ Set.range (pure : D → Ultrafilter D) ∧
      topologicalDensity (insert p (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D)) <
        topologicalWeight
          (insert p (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D)) := by
  classical
  by_contra! hall
  obtain ⟨ℱ, hℱ, hℱ_card⟩ := Set.exists_isIndependentFamily_card_two_pow D
  let gen : Set ℱ → Set (Set D) := fun S ↦
    (Subtype.val '' S) ∪ ((fun X : ℱ ↦ X.1ᶜ) '' Sᶜ) ∪
      Set.range (fun F : Finset D ↦ (F : Set D)ᶜ)
  have hgen_fip : ∀ (S : Set ℱ) (T : Finset (Set D)),
      (T : Set (Set D)) ⊆ gen S → (⋂₀ (T : Set (Set D))).Nonempty := by
    intro S T hT
    let T₁ : Finset (Set D) := T.filter (· ∈ Subtype.val '' S)
    let T₂ : Finset (Set D) := T.filter (· ∈ (fun X : ℱ ↦ X.1ᶜ) '' Sᶜ)
    let T₃ : Finset (Set D) := T.filter (· ∈ Set.range (fun F : Finset D ↦ (F : Set D)ᶜ))
    have hT₁_sub : (T₁ : Set (Set D)) ⊆ ℱ := by
      intro X hX
      rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hX)).2 with ⟨Y, -, rfl⟩
      exact Y.2
    have hex_T₂ : ∀ Y ∈ T₂, ∃ Z : ℱ, Z ∉ S ∧ Z.1ᶜ = Y := by
      intro Y hY
      rcases (Finset.mem_filter.mp hY).2 with ⟨Z, hZS, rfl⟩
      exact ⟨Z, hZS, rfl⟩
    let B : Finset (Set D) := T₂.attach.image fun Y ↦ (Classical.choose (hex_T₂ Y.1 Y.2)).1
    have hB_sub : (B : Set (Set D)) ⊆ ℱ := by
      intro Z hZ
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hZ) with ⟨Y, -, rfl⟩
      exact (Classical.choose (hex_T₂ Y.1 Y.2)).2
    have hAB_disj : Disjoint T₁ B := by
      rw [Finset.disjoint_left]
      intro X hX₁ hXB
      rcases (Finset.mem_filter.mp hX₁).2 with ⟨Y₁, hY₁S, hY₁eq⟩
      rcases Finset.mem_image.mp hXB with ⟨Y₂, -, hY₂eq⟩
      have hZ_spec := Classical.choose_spec (hex_T₂ Y₂.1 Y₂.2)
      have hZY : Classical.choose (hex_T₂ Y₂.1 Y₂.2) = Y₁ := Subtype.ext (hY₂eq.trans hY₁eq.symm)
      exact hZ_spec.1 (hZY.symm ▸ hY₁S)
    have hex_T₃ : ∀ W ∈ T₃, ∃ F : Finset D, (F : Set D)ᶜ = W :=
      fun W hW ↦ (Finset.mem_filter.mp hW).2
    let F₀ : Finset D := T₃.attach.biUnion fun W ↦ Classical.choose (hex_T₃ W.1 W.2)
    have hinf := hℱ.infinite_inter_compl hT₁_sub hB_sub hAB_disj
    obtain ⟨x, hx_inter, hxF₀⟩ := (hinf.sdiff F₀.finite_toSet).nonempty
    refine ⟨x, fun W hWT ↦ ?_⟩
    rcases hT hWT with (h1 | h2) | h3
    · exact Set.mem_iInter₂.mp hx_inter.1 W (Finset.mem_filter.mpr ⟨hWT, h1⟩)
    · have hWT₂ : W ∈ T₂ := Finset.mem_filter.mpr ⟨hWT, h2⟩
      let Z := Classical.choose (hex_T₂ W hWT₂)
      have hZB : Z.1 ∈ B := Finset.mem_image.mpr ⟨⟨W, hWT₂⟩, Finset.mem_attach _ _, rfl⟩
      exact (Classical.choose_spec (hex_T₂ W hWT₂)).2 ▸ Set.mem_iInter₂.mp hx_inter.2 Z.1 hZB
    · have hWT₃ : W ∈ T₃ := Finset.mem_filter.mpr ⟨hWT, h3⟩
      rw [← Classical.choose_spec (hex_T₃ W hWT₃)]
      intro hxF
      exact hxF₀ (Finset.mem_biUnion.mpr ⟨⟨W, hWT₃⟩, Finset.mem_attach _ _, hxF⟩)
  choose u hu using fun S : Set ℱ ↦
    Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (gen S) (hgen_fip S)
  have hu_free : ∀ S : Set ℱ, u S ∉ Set.range (pure : D → Ultrafilter D) := by
    intro S ⟨d, hd⟩
    have hmem_u : ({d} : Set D)ᶜ ∈ u S := hu S (Or.inr ⟨{d}, by simp⟩)
    rw [← hd, Ultrafilter.mem_pure] at hmem_u
    exact hmem_u rfl
  have hu_inj : Function.Injective u := by
    intro S₁ S₂ hEq
    ext X
    constructor
    · intro hX₁
      by_contra hX₂
      have h1 : X.1 ∈ u S₁ := hu S₁ (Or.inl (Or.inl ⟨X, hX₁, rfl⟩))
      have h2 : X.1ᶜ ∈ u S₂ := hu S₂ (Or.inl (Or.inr ⟨X, hX₂, rfl⟩))
      exact Ultrafilter.compl_notMem_iff.mpr h1 (hEq ▸ h2)
    · intro hX₂
      by_contra hX₁
      have h1 : X.1ᶜ ∈ u S₁ := hu S₁ (Or.inl (Or.inr ⟨X, hX₁, rfl⟩))
      have h2 : X.1 ∈ u S₂ := hu S₂ (Or.inl (Or.inl ⟨X, hX₂, rfl⟩))
      exact Ultrafilter.compl_notMem_iff.mpr (hEq ▸ h2) h1
  have htrace : ∀ p : Ultrafilter D, p ∉ Set.range (pure : D → Ultrafilter D) →
      ∃ f : D → Set D, ∀ S : Set D, S ∈ p ↔ ∃ d : D, f d ⊆ S := by
    intro p hp
    let X := (insert p (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D))
    have hw_le : topologicalWeight X ≤ #D :=
      (hall p hp).trans (topologicalDensity_ultrafilter_insert_le p)
    obtain ⟨ℬ, hℬ_basis, hℬ_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
    let x₀ : X := ⟨p, Or.inl rfl⟩
    let ℬ₀ : Set (Set X) := {B ∈ ℬ | x₀ ∈ B}
    have hℬ₀_ne : ℬ₀.Nonempty := by
      obtain ⟨B, hB, hxB, _⟩ := hℬ_basis.mem_nhds_iff.mp (Filter.univ_mem : Set.univ ∈ 𝓝 x₀)
      exact ⟨B, hB, hxB⟩
    have hℬ₀_le : #ℬ₀ ≤ #D :=
      (Cardinal.mk_le_mk_of_subset (Set.sep_subset _ _)).trans (hℬ_card.trans_le hw_le)
    obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp hℬ₀_le
    have : Nonempty ℬ₀ := ⟨hℬ₀_ne.some, hℬ₀_ne.some_mem⟩
    let enum : D → ℬ₀ := Function.invFun emb
    have henum_surj : Function.Surjective enum := Function.invFun_surjective emb.injective
    let trace : Set X → Set D := fun B ↦ {d : D | (⟨pure d, Or.inr ⟨d, rfl⟩⟩ : X) ∈ B}
    refine ⟨fun d ↦ trace (enum d).1, fun S ↦ ?_⟩
    constructor
    · intro hSp
      let W : Set X := Subtype.val ⁻¹' {v : Ultrafilter D | S ∈ v}
      have hW_open : IsOpen W := (ultrafilter_isOpen_basic S).preimage continuous_subtype_val
      obtain ⟨B, hB, hx₀B, hBW⟩ :=
        hℬ_basis.mem_nhds_iff.mp (hW_open.mem_nhds (show x₀ ∈ W from hSp))
      obtain ⟨d, hd⟩ := henum_surj ⟨B, hB, hx₀B⟩
      refine ⟨d, fun x hx ↦ Ultrafilter.mem_pure.mp (hBW (by simpa [trace, hd] using hx))⟩
    · rintro ⟨d, hd⟩
      obtain ⟨A, hAp, hAB⟩ :=
        exists_mem_nhds_ultrafilter_basis p (hℬ_basis.isOpen (enum d).2.1) (enum d).2.2
      exact Filter.mem_of_superset hAp (fun x hxA ↦ hd (hAB x hxA))
  choose f hf using fun S : Set ℱ ↦ htrace (u S) (hu_free S)
  have hf_inj : Function.Injective f := fun S₁ S₂ hEq ↦ hu_inj (by
    ext A
    rw [hf S₁ A, hf S₂ A, hEq])
  have hle_arrow : #(Set ℱ) ≤ #(D → Set D) := Cardinal.mk_le_of_injective hf_inj
  have hcard_lhs : #(Set ℱ) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #D) := by
    rw [Cardinal.mk_set, hℱ_card]
  have hcard_rhs : #(D → Set D) = (2 : Cardinal.{u}) ^ #D := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_set,
      ← Cardinal.power_mul, Cardinal.mul_eq_self (Cardinal.infinite_iff.mp ‹Infinite D›)]
  rw [hcard_lhs, hcard_rhs] at hle_arrow
  exact (Cardinal.cantor ((2 : Cardinal.{u}) ^ #D)).not_ge hle_arrow

private noncomputable def stoneCechInsertHomeomorph {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] (p : Ultrafilter D) :
    (insert p (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D)) ≃ₜ
      (insert ((compactificationEquivStoneCechOfDiscrete (I := D)).toHomeomorph p)
        (Set.range (stoneCechUnit : D → StoneCech D)) : Set (StoneCech D)) := by
  let e := (compactificationEquivStoneCechOfDiscrete (I := D)).toHomeomorph
  have himg : e '' insert p (Set.range (pure : D → Ultrafilter D)) =
      insert (e p) (Set.range (stoneCechUnit : D → StoneCech D)) := by
    rw [Set.image_insert_eq, ← Set.range_comp]
    congr 1
    exact congrArg Set.range (compactificationEquivStoneCechOfDiscrete (I := D)).comp_eq
  exact (e.image _).trans (Homeomorph.setCongr himg)

private lemma mem_range_stoneCechUnit_iff {D : Type u} [TopologicalSpace D] [DiscreteTopology D]
    (p : Ultrafilter D) :
    ((compactificationEquivStoneCechOfDiscrete (I := D)).toHomeomorph p) ∈
        Set.range (stoneCechUnit : D → StoneCech D) ↔
      p ∈ Set.range (pure : D → Ultrafilter D) := by
  let eqv := compactificationEquivStoneCechOfDiscrete (I := D)
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, eqv.toHomeomorph.injective (hd.symm ▸ eqv.apply_iota d)⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d, (eqv.apply_iota d).symm⟩

/-- Lemma `Stone-compactification` (part 1, `StoneCech` form): for every
$p \in \beta\mathbb{N} \setminus \mathbb{N}$,
$d(\mathbb{N} \cup \{p\}) < w(\mathbb{N} \cup \{p\})$. -/
theorem topologicalDensity_lt_topologicalWeight_stoneCech_nat (p : StoneCech ℕ)
    (hp : p ∉ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)) :
    topologicalDensity
        (insert p (Set.range (stoneCechUnit : ℕ → StoneCech ℕ)) : Set (StoneCech ℕ)) <
      topologicalWeight
        (insert p (Set.range (stoneCechUnit : ℕ → StoneCech ℕ)) : Set (StoneCech ℕ)) := by
  let eqv := compactificationEquivStoneCechOfDiscrete (I := ℕ)
  let q : Ultrafilter ℕ := eqv.toHomeomorph.symm p
  have hqp : eqv.toHomeomorph q = p := eqv.toHomeomorph.apply_symm_apply p
  have hq : q ∉ Set.range (pure : ℕ → Ultrafilter ℕ) := by
    rwa [← mem_range_stoneCechUnit_iff q, hqp]
  have he := stoneCechInsertHomeomorph q
  rw [hqp] at he
  rw [← he.topologicalDensity_eq, ← he.topologicalWeight_eq]
  exact topologicalDensity_lt_topologicalWeight_ultrafilter_insert_nat q hq

/-- Lemma `Stone-compactification` (part 2, `StoneCech` form): for every infinite discrete
space $D$, there exists $p \in \beta D \setminus D$ with $d(D \cup \{p\}) < w(D \cup \{p\})$. -/
theorem exists_stoneCech_topologicalDensity_lt_topologicalWeight (D : Type u) [TopologicalSpace D]
    [DiscreteTopology D] [Infinite D] :
    ∃ p : StoneCech D, p ∉ Set.range (stoneCechUnit : D → StoneCech D) ∧
      topologicalDensity
          (insert p (Set.range (stoneCechUnit : D → StoneCech D)) : Set (StoneCech D)) <
        topologicalWeight
          (insert p (Set.range (stoneCechUnit : D → StoneCech D)) : Set (StoneCech D)) := by
  obtain ⟨q, hq, hlt⟩ := exists_ultrafilter_topologicalDensity_lt_topologicalWeight D
  let eqv := compactificationEquivStoneCechOfDiscrete (I := D)
  let p := eqv.toHomeomorph q
  have hp : p ∉ Set.range (stoneCechUnit : D → StoneCech D) := by
    rwa [mem_range_stoneCechUnit_iff]
  refine ⟨p, hp, ?_⟩
  have he := stoneCechInsertHomeomorph q
  rw [← he.topologicalDensity_eq, ← he.topologicalWeight_eq]
  exact hlt

end StoneCompactification

/-! ### $CT_2$-Spaces That Are Not $CT_3$ (`ex-one-pt-com-uncountable-discrete`) -/

section Counterexamples

private lemma isOpen_singleton_ultrafilter_pure {D : Type u} (p : Ultrafilter D)
    {x : (insert p (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D))}
    {d : D} (hd : pure d = x.1) :
    IsOpen
      ({x} : Set (insert p (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D))) := by
  have hpre : (Subtype.val : _ → Ultrafilter D) ⁻¹' {u : Ultrafilter D | ({d} : Set D) ∈ u} =
      {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff, ← hd]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Ultrafilter.mem_pure.mpr rfl⟩
    obtain ⟨z, hz, hzy⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton d) h
    rw [hzy, Set.mem_singleton_iff.mp hz]
  rw [← hpre]
  exact (ultrafilter_isOpen_basic {d}).preimage continuous_subtype_val

/-- Example `ex-one-pt-com-uncountable-discrete` (part 1a, `Ultrafilter` form): for every
type $D$ and every non-principal ultrafilter $p \in \beta D \setminus D$, the subspace
$D \cup \{p\} \subseteq \beta D$ is $CT_2$ (note $p \notin D$ forces $D$ to be infinite). -/
theorem ct2Space_ultrafilter_union_singleton {D : Type u} (p : Ultrafilter D)
    (hp : p ∉ Set.range (pure : D → Ultrafilter D)) :
    CT2Space (insert p (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D)) := by
  classical
  let X := (insert p (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D))
  let x₀ : X := ⟨p, Or.inl rfl⟩
  let D_sub : Set X := {x : X | x.1 ∈ Set.range (pure : D → Ultrafilter D)}
  have hXD : D_sub ∪ {x₀} = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases x.2 with h | h
    · exact Or.inr (Subtype.ext h)
    · exact Or.inl h
  have hD_disc : DiscreteTopology D_sub := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨x, d, hd⟩
    have hpre_sub : (Subtype.val : D_sub → X) ⁻¹' {x} = {(⟨x, d, hd⟩ : D_sub)} := by
      ext y
      simp [Subtype.ext_iff]
    rw [← hpre_sub]
    exact (isOpen_singleton_ultrafilter_pure p hd).preimage continuous_subtype_val
  let cards : Set Cardinal.{u} := {#E | (E : Set D) (_ : E ∈ p)}
  have hcards_ne : cards.Nonempty := ⟨#D, Set.univ, p.univ_mem, Cardinal.mk_univ⟩
  obtain ⟨D', hD'_mem, hD'_card⟩ := csInf_mem hcards_ne
  have hD'_min : ∀ E : Set D, E ∈ p → #D' ≤ #E := fun E hEp ↦
    hD'_card ▸ csInf_le (OrderBot.bddBelow cards) ⟨E, hEp, rfl⟩
  have hD'_inf : ℵ₀ ≤ #D' := by
    by_contra! hlt
    obtain ⟨d, -, hd⟩ := Ultrafilter.eq_pure_of_finite_mem (Cardinal.lt_aleph0_iff_finite.mp hlt)
      hD'_mem
    exact hp ⟨d, hd.symm⟩
  let κ : Type u := (#D').ord.ToType
  have hκ_card : #κ = #D' := Cardinal.mk_ord_toType #D'
  let e : κ ≃ D' := Classical.choice (Cardinal.eq.mp hκ_card)
  let rD : LinearOrder D := IsWellOrder.linearOrder WellOrderingRel
  let rSum : LinearOrder (D ⊕ₗ κ) := @Sum.Lex.linearOrder D κ rD _
  let embD : D → D ⊕ₗ κ := fun d ↦
    if h : d ∈ D' then toLex (Sum.inr (e.symm ⟨d, h⟩)) else toLex (Sum.inl d)
  have hembD_inj : Function.Injective embD := fun a b hab ↦ by
    dsimp only [embD] at hab
    split_ifs at hab with ha hb hb
    · exact congrArg Subtype.val (e.symm.injective (Sum.inr.inj (toLex.injective hab)))
    · cases toLex.injective hab
    · cases toLex.injective hab
    · exact Sum.inl.inj (toLex.injective hab)
  let ordD : LinearOrder D := @LinearOrder.lift' D (D ⊕ₗ κ) rSum embD hembD_inj
  let toD : D_sub → D := fun x ↦ Classical.choose x.2
  have htoD_spec : ∀ x : D_sub, pure (toD x) = x.1.1 := fun x ↦ Classical.choose_spec x.2
  have htoD_inj : Function.Injective toD := fun x y h ↦
    Subtype.ext (Subtype.ext (by rw [← htoD_spec x, ← htoD_spec y, h]))
  let ordSub : LinearOrder D_sub := @LinearOrder.lift' D_sub D ordD toD htoD_inj
  refine ct2Space_of_unique_nonIsolated_order x₀ D_sub hXD ⟨ordSub, fun S ⟨b, hb⟩ ↦ ?_⟩
  let A : Set D := toD '' S
  have hA_not_mem : A ∉ p := by
    have hA_sub : ∃ E : Set D, #E < #D' ∧ A ⊆ D'ᶜ ∪ E := by
      by_cases hbD' : toD b ∈ D'
      · let i₀ : κ := e.symm ⟨toD b, hbD'⟩
        let E : Set D := Subtype.val '' (e '' Set.Iic i₀)
        have hE_card : #E < #D' := by
          have hIic : #(Set.Iic i₀) < #κ :=
            Cardinal.mk_Iic_lt i₀ (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
              (by rwa [hκ_card])
          exact ((Cardinal.mk_image_le.trans Cardinal.mk_image_le).trans_lt hIic).trans_eq hκ_card
        refine ⟨E, hE_card, ?_⟩
        rintro _ ⟨x, hxS, rfl⟩
        by_cases hxD' : toD x ∈ D'
        · right
          have he1 : embD (toD x) = toLex (Sum.inr (e.symm ⟨toD x, hxD'⟩)) := by
            simp [embD, hxD']
          have he2 : embD (toD b) = toLex (Sum.inr i₀) := by
            simp [embD, hbD', i₀]
          have hle := hb hxS
          change rSum.le (embD (toD x)) (embD (toD b)) at hle
          rw [he1, he2] at hle
          have hle' : e.symm ⟨toD x, hxD'⟩ ≤ i₀ :=
            (@Sum.Lex.inr_le_inr_iff D κ rD.toLE _ _ _).mp hle
          exact ⟨⟨toD x, hxD'⟩, ⟨e.symm ⟨toD x, hxD'⟩, hle', e.apply_symm_apply _⟩, rfl⟩
        · exact Or.inl hxD'
      · refine ⟨∅, by simpa using lt_of_lt_of_le Cardinal.aleph0_pos hD'_inf, ?_⟩
        rintro _ ⟨x, hxS, rfl⟩
        left
        intro hxD'
        have he1 : embD (toD x) = toLex (Sum.inr (e.symm ⟨toD x, hxD'⟩)) := by
          simp [embD, hxD']
        have he2 : embD (toD b) = toLex (Sum.inl (toD b)) := by
          simp [embD, hbD']
        have hle := hb hxS
        change rSum.le (embD (toD x)) (embD (toD b)) at hle
        rw [he1, he2] at hle
        exact @Sum.Lex.not_inr_le_inl D κ rD.toLE _ (toD b) _ hle
    obtain ⟨E, hE_card, hAE⟩ := hA_sub
    intro hAp
    have hE_mem : E ∈ p := by
      rcases Ultrafilter.union_mem_iff.mp (Filter.mem_of_superset hAp hAE) with hD'c | hEp
      · exact absurd hD'c (Ultrafilter.compl_notMem_iff.mpr hD'_mem)
      · exact hEp
    exact (hD'_min E hE_mem).not_gt hE_card
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy_compl
  by_cases hyx₀ : y = x₀
  · subst hyx₀
    let V : Set X := (Subtype.val : X → Ultrafilter D) ⁻¹' {u : Ultrafilter D | Aᶜ ∈ u}
    have hV_open : IsOpen V := (ultrafilter_isOpen_basic Aᶜ).preimage continuous_subtype_val
    have hx₀V : x₀ ∈ V := Ultrafilter.compl_mem_iff_notMem.mpr hA_not_mem
    refine Filter.mem_of_superset (hV_open.mem_nhds hx₀V) fun z hzV hzS ↦ ?_
    rcases hzS with ⟨x, hxS, rfl⟩
    have hzV' : Aᶜ ∈ (pure (toD x) : Ultrafilter D) := by
      have h1 : Aᶜ ∈ x.1.1 := hzV
      rwa [← htoD_spec x] at h1
    exact Ultrafilter.mem_pure.mp hzV' ⟨x, hxS, rfl⟩
  · have hyD : y ∈ D_sub := y.2.resolve_left (fun h ↦ hyx₀ (Subtype.ext h))
    obtain ⟨d, hd⟩ := hyD
    exact Filter.mem_of_superset ((isOpen_singleton_ultrafilter_pure p hd).mem_nhds rfl)
      (by simpa using hy_compl)

/-- Example `ex-one-pt-com-uncountable-discrete` (part 1b, `Ultrafilter` form): for every
infinite type $D$, there exists $p \in \beta D \setminus D$ such that $D \cup \{p\}$ is not
$CT_3$. -/
theorem exists_ultrafilter_not_ct3Space (D : Type u) [Infinite D] :
    ∃ p : Ultrafilter D, p ∉ Set.range (pure : D → Ultrafilter D) ∧
      ¬ CT3Space (insert p (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D)) := by
  obtain ⟨p, hp, hlt⟩ := exists_ultrafilter_topologicalDensity_lt_topologicalWeight D
  refine ⟨p, hp, fun hct3 ↦ ?_⟩
  exact hlt.ne (topologicalWeight_eq_topologicalDensity_of_ct3 _).symm

/-- Example `ex-one-pt-com-uncountable-discrete` (part 1a, `StoneCech` form): for every
discrete space $D$ and every $p \in \beta D \setminus D$, $D \cup \{p\}$ is $CT_2$
(note $p \notin D$ forces $D$ to be infinite). -/
theorem ct2Space_stoneCech_union_singleton {D : Type u} [TopologicalSpace D] [DiscreteTopology D]
    (p : StoneCech D) (hp : p ∉ Set.range (stoneCechUnit : D → StoneCech D)) :
    CT2Space (insert p (Set.range (stoneCechUnit : D → StoneCech D)) : Set (StoneCech D)) := by
  let eqv := compactificationEquivStoneCechOfDiscrete (I := D)
  let q : Ultrafilter D := eqv.toHomeomorph.symm p
  have hqp : eqv.toHomeomorph q = p := eqv.toHomeomorph.apply_symm_apply p
  have hq : q ∉ Set.range (pure : D → Ultrafilter D) := by
    rwa [← mem_range_stoneCechUnit_iff q, hqp]
  have : CT2Space (insert q (Set.range (pure : D → Ultrafilter D)) : Set (Ultrafilter D)) :=
    ct2Space_ultrafilter_union_singleton q hq
  have he := stoneCechInsertHomeomorph q
  rw [hqp] at he
  exact ct2Space_of_homeomorph he

/-- Example `ex-one-pt-com-uncountable-discrete` (part 1b, `StoneCech` form): for every infinite
discrete space $D$, there exists $p \in \beta D \setminus D$ such that $D \cup \{p\}$ is not
$CT_3$. -/
theorem exists_stoneCech_not_ct3Space (D : Type u) [TopologicalSpace D] [DiscreteTopology D]
    [Infinite D] :
    ∃ p : StoneCech D, p ∉ Set.range (stoneCechUnit : D → StoneCech D) ∧
      ¬ CT3Space (insert p (Set.range (stoneCechUnit : D → StoneCech D)) : Set (StoneCech D)) := by
  obtain ⟨p, hp, hlt⟩ := exists_stoneCech_topologicalDensity_lt_topologicalWeight D
  refine ⟨p, hp, fun hct3 ↦ ?_⟩
  exact hlt.ne (topologicalWeight_eq_topologicalDensity_of_ct3 _).symm

/-- Summary (§10, L1593): for every $p \in \beta\mathbb{N} \setminus \mathbb{N}$, the space
$\mathbb{N} \cup \{p\}$ is not $CT_3$. -/
theorem not_ct3Space_stoneCech_nat_insert (p : StoneCech ℕ)
    (hp : p ∉ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)) :
    ¬ CT3Space
      (insert p (Set.range (stoneCechUnit : ℕ → StoneCech ℕ)) : Set (StoneCech ℕ)) := by
  intro _
  exact (topologicalDensity_lt_topologicalWeight_stoneCech_nat p hp).ne
    (topologicalWeight_eq_topologicalDensity_of_ct3 _).symm

/-! ### The Sequence Hyperfan $S_I$ (`SeqHyperfan`) -/

private def seqHyperfanRel {I : Type u} (a b : Σ (_ : I), OnePoint ℕ) : Prop :=
  a = b ∨ (a.2 = OnePoint.infty ∧ b.2 = OnePoint.infty)

/-- Setoid collapsing all points at infinity in $\bigoplus_{i \in I} (\mathbb{N} \cup \{\infty\})$
to a single apex point. -/
def seqHyperfanSetoid (I : Type u) : Setoid (Σ (_ : I), OnePoint ℕ) where
  r := seqHyperfanRel
  iseqv :=
    { refl := fun a ↦ Or.inl rfl
      symm := by
        rintro a b (rfl | ⟨ha, hb⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb, ha⟩
      trans := by
        rintro a b c (rfl | ⟨ha, hb⟩) hbc
        · exact hbc
        · rcases hbc with rfl | ⟨_, hc⟩
          · exact Or.inr ⟨ha, hb⟩
          · exact Or.inr ⟨ha, hc⟩ }

/-- The **sequence hyperfan** $S_I = \bigoplus_{i \in I} S_i / \{x_{i, \infty} \mid i \in I\}$,
formed by identifying the limit points of $|I|$ convergent sequences $S_i = \mathbb{N}^+$. -/
def SeqHyperfan (I : Type u) : Type u :=
  Quotient (seqHyperfanSetoid I)

instance instTopologicalSpaceSeqHyperfan (I : Type u) : TopologicalSpace (SeqHyperfan I) :=
  inferInstanceAs (TopologicalSpace (Quotient (seqHyperfanSetoid I)))

/-- The $n$-th isolated point on the $i$-th branch of the sequence hyperfan `SeqHyperfan I`. -/
def SeqHyperfan.pt {I : Type u} (i : I) (n : ℕ) : SeqHyperfan I :=
  Quotient.mk (seqHyperfanSetoid I) ⟨i, (n : OnePoint ℕ)⟩

/-- The unique non-isolated apex point of `SeqHyperfan I` obtained by collapsing all limits. -/
noncomputable def SeqHyperfan.apex {I : Type u} [Nonempty I] : SeqHyperfan I :=
  Quotient.mk (seqHyperfanSetoid I) ⟨Classical.arbitrary I, OnePoint.infty⟩

private lemma seqHyperfan_mk_infty {I : Type u} [Nonempty I] (i : I) :
    Quotient.mk (seqHyperfanSetoid I) ⟨i, OnePoint.infty⟩ = SeqHyperfan.apex (I := I) :=
  Quotient.sound (Or.inr ⟨rfl, rfl⟩)

/-- Injectivity of the branch-sequence indexing `(i, n) ↦ SeqHyperfan.pt i n`. -/
theorem SeqHyperfan.pt_injective {I : Type u} :
    Function.Injective (fun p : I × ℕ ↦ SeqHyperfan.pt p.1 p.2) := by
  rintro ⟨i, n⟩ ⟨j, m⟩ h
  rcases Quotient.exact h with heq | ⟨hn, -⟩
  · cases heq
    rfl
  · exact absurd hn (OnePoint.coe_ne_infty n)

/-- Every branch point `SeqHyperfan.pt i n` is distinct from `SeqHyperfan.apex`. -/
theorem SeqHyperfan.pt_ne_apex {I : Type u} [Nonempty I] (i : I) (n : ℕ) :
    SeqHyperfan.pt i n ≠ SeqHyperfan.apex := by
  intro h
  rcases Quotient.exact h with heq | ⟨hn, -⟩
  · exact OnePoint.coe_ne_infty n (congrArg Sigma.snd heq)
  · exact OnePoint.coe_ne_infty n hn

/-- Every point of `SeqHyperfan I` is either `SeqHyperfan.apex` or `SeqHyperfan.pt i n`. -/
theorem SeqHyperfan.eq_apex_or_exists_pt {I : Type u} [Nonempty I] (x : SeqHyperfan I) :
    x = SeqHyperfan.apex ∨ ∃ (i : I) (n : ℕ), x = SeqHyperfan.pt i n :=
  Quotient.inductionOn x fun ⟨i, y⟩ ↦
    OnePoint.rec (Or.inl (seqHyperfan_mk_infty i)) (fun n ↦ Or.inr ⟨i, n, rfl⟩) y

/-- Characterization of open sets in `SeqHyperfan I`: $U$ is open if and only if whenever
`SeqHyperfan.apex ∈ U`, $U$ contains all but finitely many points of every branch $i \in I$. -/
theorem seqHyperfan_isOpen_iff {I : Type u} [Nonempty I] {U : Set (SeqHyperfan I)} :
    IsOpen U ↔ (SeqHyperfan.apex ∈ U → ∀ i : I, {n : ℕ | SeqHyperfan.pt i n ∉ U}.Finite) := by
  change IsOpen (Quotient.mk (seqHyperfanSetoid I) ⁻¹' U) ↔ _
  rw [isOpen_sigma_iff]
  constructor
  · intro h ha i
    have hi := (OnePoint.isOpen_def.mp (h i)).1 (by
      change Quotient.mk (seqHyperfanSetoid I) ⟨i, OnePoint.infty⟩ ∈ U
      rwa [seqHyperfan_mk_infty i])
    exact isCompact_iff_finite.mp hi
  · intro h i
    refine OnePoint.isOpen_def.mpr ⟨fun hinf ↦ isCompact_iff_finite.mpr (h ?_ i),
      isOpen_discrete _⟩
    change Quotient.mk (seqHyperfanSetoid I) ⟨i, OnePoint.infty⟩ ∈ U at hinf
    rwa [seqHyperfan_mk_infty i] at hinf

instance instT1SpaceSeqHyperfan {I : Type u} [Nonempty I] : T1Space (SeqHyperfan I) := by
  refine ⟨fun x ↦ ?_⟩
  rw [← isOpen_compl_iff, seqHyperfan_isOpen_iff]
  intro hx i
  rcases SeqHyperfan.eq_apex_or_exists_pt x with rfl | ⟨j, n, rfl⟩
  · exact absurd rfl hx
  · refine (Set.finite_singleton n).subset fun m hm ↦ ?_
    exact (Prod.mk.inj (SeqHyperfan.pt_injective (not_not.mp hm))).2

/-- Example `ex-one-pt-com-uncountable-discrete` (part 2a): every sequence hyperfan
`SeqHyperfan I` (for nonempty $I$) is $CT_2$. -/
theorem ct2Space_seqHyperfan {I : Type u} [Nonempty I] : CT2Space (SeqHyperfan I) := by
  classical
  let D : Set (SeqHyperfan I) := Set.range (fun p : I × ℕ ↦ SeqHyperfan.pt p.1 p.2)
  have hXD : D ∪ {SeqHyperfan.apex} = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases SeqHyperfan.eq_apex_or_exists_pt x with rfl | ⟨i, n, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨(i, n), rfl⟩
  have hD_disc : DiscreteTopology D := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨_, ⟨i, n⟩, rfl⟩
    have hopen : IsOpen ({SeqHyperfan.pt i n} : Set (SeqHyperfan I)) := by
      rw [seqHyperfan_isOpen_iff]
      intro h
      exact absurd (Eq.symm h) (SeqHyperfan.pt_ne_apex i n)
    have hpre : (Subtype.val : D → SeqHyperfan I) ⁻¹' {SeqHyperfan.pt i n} =
        {(⟨SeqHyperfan.pt i n, ⟨(i, n), rfl⟩⟩ : D)} := by
      ext y
      simp [Subtype.ext_iff]
    rw [← hpre]
    exact hopen.preimage continuous_subtype_val
  let toProd : D → I × ℕ := fun x ↦ Classical.choose x.2
  have htoProd_spec : ∀ x : D, SeqHyperfan.pt (toProd x).1 (toProd x).2 = x.1 :=
    fun x ↦ Classical.choose_spec x.2
  have htoProd_inj : Function.Injective toProd := fun x y h ↦
    Subtype.ext (by rw [← htoProd_spec x, ← htoProd_spec y, h])
  let rI : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let ordLex : LinearOrder (Lex (ℕ × I)) := @Prod.Lex.instLinearOrder ℕ I _ rI
  let toLexProd : I × ℕ → Lex (ℕ × I) := fun p ↦ toLex (p.2, p.1)
  have htoLex_inj : Function.Injective toLexProd := fun a b h ↦ by
    have h' := Prod.ext_iff.mp (ofLex.injective (show toLex (a.2, a.1) = toLex (b.2, b.1) from h))
    exact Prod.ext h'.2 h'.1
  let ordProd : LinearOrder (I × ℕ) := @LinearOrder.lift' (I × ℕ) (Lex (ℕ × I)) ordLex toLexProd
    htoLex_inj
  let ordD : LinearOrder D := @LinearOrder.lift' D (I × ℕ) ordProd toProd htoProd_inj
  refine ct2Space_of_unique_nonIsolated_order SeqHyperfan.apex D hXD ⟨ordD, fun S ⟨b, hb⟩ ↦ ?_⟩
  rw [← isOpen_compl_iff, seqHyperfan_isOpen_iff]
  intro _ i
  refine (Set.finite_le_nat (toProd b).2).subset fun n hn ↦ ?_
  obtain ⟨x, hxS, hxeq⟩ := not_not.mp hn
  have hle := hb hxS
  change ordLex.le (toLex ((toProd x).2, (toProd x).1))
    (toLex ((toProd b).2, (toProd b).1)) at hle
  have heq_prod : (i, n) = toProd x :=
    SeqHyperfan.pt_injective (hxeq.symm.trans (htoProd_spec x).symm)
  rw [← heq_prod] at hle
  rcases (@Prod.Lex.le_iff ℕ I _ rI.toLE _ _).mp hle with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- The topological density of `SeqHyperfan I` for infinite $I$ equals `#I`. -/
theorem topologicalDensity_seqHyperfan {I : Type u} [Infinite I] :
    topologicalDensity (SeqHyperfan I) = #I := by
  refine le_antisymm ?_ ?_
  · let D : Set (SeqHyperfan I) := Set.range (fun p : I × ℕ ↦ SeqHyperfan.pt p.1 p.2)
    have hD_dense : Dense D := by
      rw [dense_iff_inter_open]
      intro U hU ⟨x, hxU⟩
      rcases SeqHyperfan.eq_apex_or_exists_pt x with rfl | ⟨i, n, rfl⟩
      · have hfin := (seqHyperfan_isOpen_iff.mp hU) hxU (Classical.arbitrary I)
        obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff hfin).nonempty
        exact ⟨SeqHyperfan.pt (Classical.arbitrary I) n, by simpa using hn.2,
          ⟨(Classical.arbitrary I, n), rfl⟩⟩
      · exact ⟨SeqHyperfan.pt i n, hxU, ⟨(i, n), rfl⟩⟩
    have hD_card : #D ≤ #I := by
      have hle : #D ≤ #(I × ℕ) := Cardinal.mk_range_le
      have hI_inf : ℵ₀ ≤ #I := Cardinal.infinite_iff.mp ‹Infinite I›
      rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0,
        Cardinal.mul_eq_left hI_inf hI_inf Cardinal.aleph0_pos.ne'] at hle
      exact hle
    exact (topologicalDensity_le_card_of_dense hD_dense).trans hD_card
  · obtain ⟨E, hE_dense, hE_card⟩ := exists_dense_card_eq_topologicalDensity (SeqHyperfan I)
    rw [← hE_card]
    let emb : I → E := fun i ↦ ⟨SeqHyperfan.pt i 0, by
      have hopen : IsOpen ({SeqHyperfan.pt i 0} : Set (SeqHyperfan I)) := by
        rw [seqHyperfan_isOpen_iff]
        intro h
        exact absurd (Eq.symm h) (SeqHyperfan.pt_ne_apex i 0)
      obtain ⟨y, hy⟩ := hE_dense.inter_open_nonempty {SeqHyperfan.pt i 0} hopen ⟨_, rfl⟩
      rcases hy with ⟨hy1, hyE⟩
      rwa [Set.mem_singleton_iff.mp hy1] at hyE⟩
    have hemb : Function.Injective emb := fun i j h ↦
      (Prod.mk.inj (SeqHyperfan.pt_injective (congrArg Subtype.val h))).1
    exact Cardinal.mk_le_of_injective hemb

/-- For every infinite $I$, `#I < topologicalWeight (SeqHyperfan I)`. -/
theorem card_lt_topologicalWeight_seqHyperfan {I : Type u} [Infinite I] :
    #I < topologicalWeight (SeqHyperfan I) := by
  classical
  by_contra! hw_le
  obtain ⟨ℬ, hℬ_basis, hℬ_card⟩ :=
    exists_isTopologicalBasis_card_eq_topologicalWeight (SeqHyperfan I)
  let ℬ₀ : Set (Set (SeqHyperfan I)) := {B ∈ ℬ | SeqHyperfan.apex ∈ B}
  have hℬ₀_le : #ℬ₀ ≤ #I :=
    (Cardinal.mk_le_mk_of_subset (Set.sep_subset _ _)).trans (hℬ_card.trans_le hw_le)
  obtain ⟨φ⟩ := (Cardinal.le_def _ _).mp hℬ₀_le
  have hex_k : ∀ B : ℬ₀, ∃ k : ℕ, SeqHyperfan.pt (φ B) k ∈ B.1 := fun B ↦ by
    have hfin := (seqHyperfan_isOpen_iff.mp (hℬ_basis.isOpen B.2.1)) B.2.2 (φ B)
    obtain ⟨k, hk⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    exact ⟨k, by simpa using hk.2⟩
  choose k hk using hex_k
  let A : Set (SeqHyperfan I) := {x | ∃ B : ℬ₀, x = SeqHyperfan.pt (φ B) (k B)}
  let U : Set (SeqHyperfan I) := Aᶜ
  have hU_open : IsOpen U := by
    rw [seqHyperfan_isOpen_iff]
    intro _ i
    by_cases hi : ∃ B : ℬ₀, φ B = i
    · obtain ⟨B₀, rfl⟩ := hi
      refine (Set.finite_singleton (k B₀)).subset fun n hn ↦ ?_
      rcases not_not.mp hn with ⟨B₁, hB₁⟩
      have hpair := @SeqHyperfan.pt_injective I (φ B₀, n) (φ B₁, k B₁) hB₁
      have hφeq : B₀ = B₁ := φ.injective (Prod.mk.inj hpair).1
      subst hφeq
      exact (Prod.mk.inj hpair).2
    · refine Set.finite_empty.subset fun n hn ↦ ?_
      rcases not_not.mp hn with ⟨B₁, hB₁⟩
      exact hi ⟨B₁, (Prod.mk.inj (@SeqHyperfan.pt_injective I (i, n) (φ B₁, k B₁) hB₁)).1.symm⟩
  have hU_mem : SeqHyperfan.apex ∈ U := by
    rintro ⟨B, hB⟩
    exact absurd hB.symm (SeqHyperfan.pt_ne_apex (φ B) (k B))
  obtain ⟨B, hB, hxB, hBU⟩ := hℬ_basis.mem_nhds_iff.mp (hU_open.mem_nhds hU_mem)
  let B₀ : ℬ₀ := ⟨B, hB, hxB⟩
  exact hBU (hk B₀) ⟨B₀, rfl⟩

/-- Example `ex-one-pt-com-uncountable-discrete` (part 2b): for every infinite $I$, the
sequence hyperfan `SeqHyperfan I` is not $CT_3$. -/
theorem not_ct3Space_seqHyperfan {I : Type u} [Infinite I] : ¬ CT3Space (SeqHyperfan I) := by
  intro hct3
  have hlt : topologicalDensity (SeqHyperfan I) < topologicalWeight (SeqHyperfan I) := by
    rw [topologicalDensity_seqHyperfan]
    exact card_lt_topologicalWeight_seqHyperfan
  exact hlt.ne (topologicalWeight_eq_topologicalDensity_of_ct3 _).symm

end Counterexamples

end Papers.arxiv_2608_13086
