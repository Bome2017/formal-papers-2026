module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, "On a theorem of Artin and
   the dimension of the space spanned by the rational valued characters of a group",
   arXiv:2601.12185 (v3), https://arxiv.org/abs/2601.12185. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2601_12185.ArtinTheorem
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RepresentationTheory.CharacterTable.Table

/-!
# Dimension and Bases of the Rational-Character Span

This module formalizes Theorems 2, 3, and 5 from `arXiv:2601.12185v3`, together with a witness on
`Multiplicative (ZMod 2 × ZMod 2)` showing that cyclicity of the $C_i$ is necessary in Theorem 5,
an illustrative remark on `Multiplicative (ZMod 3)` showing why Theorem 5 quantifies over all
rational-valued characters rather than only irreducible ones, and a non-degenerate witness on
`DihedralGroup 3`.

## Main declarations

- `Papers.arxiv_2601_12185.linearIndependent_conjZPowersIndicator` and
  `Papers.arxiv_2601_12185.basisConjZPowersIndicator`: the indicator functions $\Phi_o$ form a
  basis of `rationalCharacterSpan G`.
- `Papers.arxiv_2601_12185.finrank_rationalCharacterSpan`: **Theorem 2**
  (`artinandncc_2026_Oct_2026.tex:107-109`),
  $\dim_{\mathbb{C}} \mathrm{span}_{\mathbb{C}}\{\chi \text{ rational character}\} =
  |\mathrm{CyclicOrbitType}(G)|$.
- `Papers.arxiv_2601_12185.indTrivial_span_eq_iff` and
  `Papers.arxiv_2601_12185.indTrivial_isBasis_iff`: **Theorem 3**
  (`artinandncc_2026_Oct_2026.tex:113-119`), characterizing spanning families and bases among
  induced trivial characters $(1_{C_i})^G$ of cyclic subgroups.
- `Papers.arxiv_2601_12185.isaacs_artin_restatement`: **Theorem 5**
  (`artinandncc_2026_Oct_2026.tex:129-131`), making explicit the implicit cyclic-subgroup
  assumption `∀ i, IsCyclic (C i)` carried over from Theorem 3.
- `Papers.arxiv_2601_12185.restatement_noncyclic_counterexample`: witness on
  `Multiplicative (ZMod 2 × ZMod 2)` showing cyclicity of the $C_i$ is necessary in Theorem 5.
- `Papers.arxiv_2601_12185.restatement_irreducible_counterexample`: illustrative mathematical
  remark on `Multiplicative (ZMod 3)` showing that restricting to rational-valued irreducible
  characters would not suffice.
- `Papers.arxiv_2601_12185.dihedral3_rationalCharacterSpan_witness`: non-degenerate witness on
  $S_3 \simeq D_3$.

## Source correspondence

- `artinandncc_2026_Oct_2026.tex` (`arXiv:2601.12185v3`):
  - Section 1, Theorem 2 (`artinandncc_2026_Oct_2026.tex:107-109`): `finrank_rationalCharacterSpan`.
  - Section 1, Theorem 3 (`artinandncc_2026_Oct_2026.tex:113-119`): `indTrivial_span_eq_iff`,
    `indTrivial_isBasis_iff`.
  - Section 1, Theorem 5 (`artinandncc_2026_Oct_2026.tex:129-131`): `isaacs_artin_restatement`.
  - Section 2 (`artinandncc_2026_Oct_2026.tex:148-170`): proofs via `basisConjZPowersIndicator`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2601_12185

open TauCeti

section DimensionAndBasis

variable {G : Type*} [Group G] [Finite G]

/-- The indicator functions $\Phi_o$ of the cyclic-orbit equivalence classes $\mathcal{C}_o$ are
linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_conjZPowersIndicator :
    LinearIndependent ℂ (fun o : CyclicOrbitType G ↦ conjZPowersIndicator o) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg o ↦ ?_
  obtain ⟨x, hx⟩ := cyclicOrbitOf_surjective o
  have hval := congrFun (congrArg Subtype.val hg) x
  rw [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_zero, Pi.zero_apply,
    Finset.sum_eq_single o] at hval
  · rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, conjZPowersIndicator_apply,
      ite_eq_left (mem_conjZPowersClass_iff.mpr hx), mul_one] at hval
    exact hval
  · intro o' _ ho'
    rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, conjZPowersIndicator_apply,
      ite_eq_right (fun hmem ↦ ho' (hx ▸ (mem_conjZPowersClass_iff.mp hmem).symm)), mul_zero]
  · intro ho
    exact absurd (Finset.mem_univ o) ho

variable (G)

/-- The indicator functions $\Phi_o$ form a $\mathbb{C}$-basis of `rationalCharacterSpan G`. -/
noncomputable def basisConjZPowersIndicator :
    Module.Basis (CyclicOrbitType G) ℂ (rationalCharacterSpan G) :=
  Module.Basis.mk
    (v := fun o : CyclicOrbitType G ↦
      ⟨conjZPowersIndicator o, conjZPowersIndicator_mem_rationalCharacterSpan o⟩)
    (linearIndependent_conjZPowersIndicator.of_comp (rationalCharacterSpan G).subtype)
    (by
      rw [top_le_iff]
      have hle : rationalCharacterSpan G ≤
          Submodule.span ℂ (Set.range (fun o : CyclicOrbitType G ↦ conjZPowersIndicator o)) := by
        rw [rationalCharacterSpan_def, Submodule.span_le]
        rintro χ ⟨hχ, hrat⟩
        obtain ⟨m, hm⟩ := exists_int_comb_conjZPowersIndicator hχ.mem_virtualCharacters hrat
        rw [hm]
        exact Submodule.sum_mem _ fun o _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, rfl⟩)
      refine Submodule.eq_top_iff'.mpr fun ⟨f, hf⟩ ↦ ?_
      have hmem : f ∈ Submodule.span ℂ
          (Set.range (fun o : CyclicOrbitType G ↦ conjZPowersIndicator o)) := hle hf
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hsub : (⟨f, hf⟩ : rationalCharacterSpan G) =
          ∑ o : CyclicOrbitType G, c o •
            ⟨conjZPowersIndicator o, conjZPowersIndicator_mem_rationalCharacterSpan o⟩ :=
        Subtype.ext (by simpa [Submodule.coe_sum] using hc.symm)
      rw [hsub]
      exact Submodule.sum_mem _ fun o _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, rfl⟩))

/-- The dimension of the $\mathbb{C}$-subspace of class functions spanned by the rational-valued
characters of $G$ equals the number of conjugacy classes of cyclic subgroups of $G$. -/
theorem finrank_rationalCharacterSpan :
    Module.finrank ℂ (rationalCharacterSpan G) = Nat.card (CyclicOrbitType G) := by
  rw [Module.finrank_eq_card_basis (basisConjZPowersIndicator G), Nat.card_eq_fintype_card]

variable {G}

omit [Finite G] in
private lemma isConjugate_symm {H₁ H₂ : Subgroup G} (h : Subgroup.IsConjugate H₁ H₂) :
    Subgroup.IsConjugate H₂ H₁ := by
  obtain ⟨g, rfl⟩ := Subgroup.isConjugate_iff.mp h
  refine Subgroup.isConjugate_iff.mpr ⟨g⁻¹, ?_⟩
  ext x
  simp

/-- For cyclic subgroups $C_1, \dots, C_n \le G$, the induced trivial characters
$(1_{C_1})^G, \dots, (1_{C_n})^G$ span `rationalCharacterSpan G` if and only if every conjugacy
class of cyclic subgroups of $G$ is represented among the $C_i$. -/
theorem indTrivial_span_eq_iff {n : ℕ} (C : Fin n → Subgroup G) (hC : ∀ i, IsCyclic (C i)) :
    Submodule.span ℂ (Set.range (fun i : Fin n ↦ indTrivial (C i))) =
      rationalCharacterSpan G ↔
      ∀ H : Subgroup G, IsCyclic H → ∃ i : Fin n, Subgroup.IsConjugate H (C i) := by
  constructor
  · intro hspan H hH
    classical
    let f : Fin n → CyclicOrbitType G := fun i ↦ cyclicOrbitTypeMk (C i) (hC i)
    let T : Finset (CyclicOrbitType G) := Finset.univ.image f
    have hex : ∀ o : T, ∃ i : Fin n, f i = o.1 := fun ⟨o, ho⟩ ↦ by
      simpa [T] using Finset.mem_image.mp ho
    choose idx hidx using hex
    have hsub : Submodule.span ℂ (Set.range (fun i : Fin n ↦ indTrivial (C i))) ≤
        Submodule.span ℂ (Set.range (fun o : T ↦ indTrivial (C (idx o)))) := by
      refine Submodule.span_le.mpr ?_
      rintro - ⟨i, rfl⟩
      let o : T := ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      have hconj : Subgroup.IsConjugate (C i) (C (idx o)) :=
        (cyclicOrbitTypeMk_eq_iff (hC i) (hC (idx o))).mp (hidx o).symm
      dsimp only
      rw [indTrivial_eq_of_isConjugate hconj]
      exact Submodule.subset_span ⟨o, rfl⟩
    rw [hspan] at hsub
    have hfin_le : Module.finrank ℂ (rationalCharacterSpan G) ≤
        Module.finrank ℂ (Submodule.span ℂ (Set.range (fun o : T ↦ indTrivial (C (idx o))))) :=
      Submodule.finrank_mono hsub
    have hspan_le : Module.finrank ℂ
        (Submodule.span ℂ (Set.range (fun o : T ↦ indTrivial (C (idx o))))) ≤ T.card := by
      refine (finrank_span_le_card (R := ℂ)
        (Set.range (fun o : T ↦ indTrivial (C (idx o))))).trans ?_
      rw [Set.toFinset_card]
      exact (Fintype.card_range_le _).trans_eq (Fintype.card_coe T)
    have hcard_le : Fintype.card (CyclicOrbitType G) ≤ T.card := by
      have hdim := finrank_rationalCharacterSpan G
      rw [Nat.card_eq_fintype_card] at hdim
      exact hdim ▸ hfin_le.trans hspan_le
    have hTun : T = Finset.univ :=
      Finset.eq_univ_of_card T (le_antisymm (Finset.card_le_univ T) hcard_le)
    have hmem : cyclicOrbitTypeMk H hH ∈ T := hTun ▸ Finset.mem_univ _
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, isConjugate_symm ((cyclicOrbitTypeMk_eq_iff (hC i) hH).mp hi)⟩
  · intro hcov
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro - ⟨i, rfl⟩
      exact indTrivial_mem_rationalCharacterSpan (C i)
    · rw [rationalCharacterSpan_def, Submodule.span_le]
      rintro χ ⟨hχ, hrat⟩
      obtain ⟨a, -, ha⟩ := isaacs_artin_theorem hχ hrat
      classical
      let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
      rw [ha, finsum_cond_eq_sum_of_cond_iff
        (f := fun H : Subgroup G ↦
          ((a H : ℂ) / (H.relIndex (Subgroup.normalizer (H : Set G)) : ℂ)) • indTrivial H)
        (p := fun H : Subgroup G ↦ IsCyclic H)
        (t := Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H)) (by simp)]
      refine Submodule.sum_mem _ fun H hH ↦ Submodule.smul_mem _ _ ?_
      have hHcyc : IsCyclic H := by simpa using hH
      obtain ⟨i, hi⟩ := hcov H hHcyc
      rw [indTrivial_eq_of_isConjugate hi]
      exact Submodule.subset_span ⟨i, rfl⟩

/-- For cyclic subgroups $C_1, \dots, C_n \le G$, the induced trivial characters
$(1_{C_1})^G, \dots, (1_{C_n})^G$ form a basis of `rationalCharacterSpan G` if and only if the
$C_i$ form a complete set of pairwise non-conjugate representatives of the conjugacy classes of
cyclic subgroups of $G$. -/
theorem indTrivial_isBasis_iff {n : ℕ} (C : Fin n → Subgroup G) (hC : ∀ i, IsCyclic (C i)) :
    (LinearIndependent ℂ (fun i : Fin n ↦ indTrivial (C i)) ∧
        Submodule.span ℂ (Set.range (fun i : Fin n ↦ indTrivial (C i))) =
          rationalCharacterSpan G) ↔
      (∀ H : Subgroup G, IsCyclic H → ∃ i : Fin n, Subgroup.IsConjugate H (C i)) ∧
        Pairwise (fun i j : Fin n ↦ ¬ Subgroup.IsConjugate (C i) (C j)) := by
  constructor
  · rintro ⟨hlin, hspan⟩
    refine ⟨(indTrivial_span_eq_iff C hC).mp hspan, fun i j hij hconj ↦ ?_⟩
    have heq : indTrivial (C i) = indTrivial (C j) := indTrivial_eq_of_isConjugate hconj
    exact hij (hlin.injective heq)
  · rintro ⟨hcov, hpair⟩
    have hspan : Submodule.span ℂ (Set.range (fun i : Fin n ↦ indTrivial (C i))) =
        rationalCharacterSpan G := (indTrivial_span_eq_iff C hC).mpr hcov
    refine ⟨?_, hspan⟩
    let f : Fin n → CyclicOrbitType G := fun i ↦ cyclicOrbitTypeMk (C i) (hC i)
    have hsurj : Function.Surjective f := fun o ↦ by
      obtain ⟨H, hH, rfl⟩ := exists_rep_cyclicOrbitType o
      obtain ⟨i, hi⟩ := hcov H hH
      exact ⟨i, (cyclicOrbitTypeMk_eq_iff (hC i) hH).mpr (isConjugate_symm hi)⟩
    have hinj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      exact hpair hne ((cyclicOrbitTypeMk_eq_iff (hC i) (hC j)).mp hij)
    let e : Fin n ≃ CyclicOrbitType G := Equiv.ofBijective f ⟨hinj, hsurj⟩
    have hcard : Fintype.card (Fin n) = Module.finrank ℂ (rationalCharacterSpan G) := by
      rw [finrank_rationalCharacterSpan, Nat.card_eq_fintype_card, Fintype.card_congr e]
    let v : Fin n → rationalCharacterSpan G :=
      fun i ↦ ⟨indTrivial (C i), indTrivial_mem_rationalCharacterSpan (C i)⟩
    have htop : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
      rw [top_le_iff]
      refine Submodule.eq_top_iff'.mpr fun ⟨x, hx⟩ ↦ ?_
      have hx' : x ∈ Submodule.span ℂ (Set.range (fun i : Fin n ↦ indTrivial (C i))) :=
        hspan ▸ hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx'
      obtain ⟨c, hc⟩ := hx'
      have hsub : (⟨x, hx⟩ : rationalCharacterSpan G) = ∑ i : Fin n, c i • v i :=
        Subtype.ext (by simpa [v, Submodule.coe_sum] using hc.symm)
      rw [hsub]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hv_lin : LinearIndependent ℂ v :=
      linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard
    exact LinearIndependent.map' hv_lin (rationalCharacterSpan G).subtype
      (Submodule.ker_subtype (rationalCharacterSpan G))

/-- **Theorem 5** (`artinandncc_2026_Oct_2026.tex:129-131`): for cyclic subgroups
$C_1, \dots, C_n \le G$, every cyclic subgroup of $G$ is conjugate to one of $C_1, \dots, C_n$ if
and only if every rational-valued character of $G$ is a $\mathbb{Q}$-linear combination of
$(1_{C_1})^G, \dots, (1_{C_n})^G$. The hypothesis `hC : ∀ i, IsCyclic (C i)` makes explicit the
cyclicity assumption carried over from Theorem 3 (`artinandncc_2026_Oct_2026.tex:113-119`, invoked
in the proof at `artinandncc_2026_Oct_2026.tex:169`) and shown necessary by
`restatement_noncyclic_counterexample`. -/
theorem isaacs_artin_restatement {n : ℕ} (C : Fin n → Subgroup G) (hC : ∀ i, IsCyclic (C i)) :
    (∀ H : Subgroup G, IsCyclic H → ∃ i : Fin n, Subgroup.IsConjugate H (C i)) ↔
      ∀ χ : ClassFunction ℂ G, IsCharacter χ → IsRationalValued χ.1 →
        ∃ c : Fin n → ℚ, χ = ∑ i : Fin n, (c i : ℂ) • indTrivial (C i) := by
  constructor
  · intro hcov χ hχ hrat
    classical
    let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
    obtain ⟨a, -, ha⟩ := isaacs_artin_theorem hχ hrat
    have hex : ∀ H : {H : Subgroup G // IsCyclic H},
        ∃ i : Fin n, Subgroup.IsConjugate H.1 (C i) := fun ⟨H, hH⟩ ↦ hcov H hH
    choose idx hidx using hex
    let c : Fin n → ℚ := fun i ↦
      ∑ H : {H : Subgroup G // IsCyclic H},
        if idx H = i then
          (a H.1 : ℚ) / (H.1.relIndex (Subgroup.normalizer (H.1 : Set G)) : ℚ)
        else 0
    refine ⟨c, ?_⟩
    rw [ha, finsum_cond_eq_sum_of_cond_iff
      (f := fun H : Subgroup G ↦
        ((a H : ℂ) / (H.relIndex (Subgroup.normalizer (H : Set G)) : ℂ)) • indTrivial H)
      (p := fun H : Subgroup G ↦ IsCyclic H)
      (t := Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H)) (by simp)]
    have hsub : (∑ H ∈ Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H),
        ((a H : ℂ) / (H.relIndex (Subgroup.normalizer (H : Set G)) : ℂ)) • indTrivial H) =
        ∑ H : {H : Subgroup G // IsCyclic H},
          ((a H.1 : ℂ) / (H.1.relIndex (Subgroup.normalizer (H.1 : Set G)) : ℂ)) •
            indTrivial (C (idx H)) := by
      have hsub1 : (∑ H ∈ Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H),
          ((a H : ℂ) / (H.relIndex (Subgroup.normalizer (H : Set G)) : ℂ)) • indTrivial H) =
          ∑ H : {H : Subgroup G // IsCyclic H},
            ((a H.1 : ℂ) / (H.1.relIndex (Subgroup.normalizer (H.1 : Set G)) : ℂ)) •
              indTrivial H.1 := by
        exact Finset.sum_subtype (Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H))
          (p := fun H : Subgroup G ↦ IsCyclic H) (fun H ↦ by simp) (fun H ↦ ((a H : ℂ) /
            (H.relIndex (Subgroup.normalizer (H : Set G)) : ℂ)) • indTrivial H)
      rw [hsub1]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [indTrivial_eq_of_isConjugate (hidx H)]
    rw [hsub]
    simp only [c]
    have hswap : (∑ i : Fin n,
        ((∑ H : {H : Subgroup G // IsCyclic H},
          if idx H = i then
            (a H.1 : ℚ) / (H.1.relIndex (Subgroup.normalizer (H.1 : Set G)) : ℚ)
          else 0 : ℚ) : ℂ) • indTrivial (C i)) =
        ∑ i : Fin n, ∑ H : {H : Subgroup G // IsCyclic H},
          if idx H = i then
            ((a H.1 : ℂ) / (H.1.relIndex (Subgroup.normalizer (H.1 : Set G)) : ℂ)) •
              indTrivial (C (idx H))
          else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      split_ifs with h
      · rw [h]
        push_cast
        rfl
      · simp
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    simp
  · intro hrat_comb
    refine (indTrivial_span_eq_iff C hC).mp (le_antisymm (Submodule.span_le.mpr ?_) ?_)
    · rintro - ⟨i, rfl⟩
      exact indTrivial_mem_rationalCharacterSpan (C i)
    · rw [rationalCharacterSpan_def, Submodule.span_le]
      rintro χ ⟨hχ, hrat⟩
      obtain ⟨c, rfl⟩ := hrat_comb χ hχ hrat
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end DimensionAndBasis

section IllustrativeCounterexamples

/-- **Illustrative remark on irreducible rational-valued characters**: on
$G = \mathbb{Z}/3\mathbb{Z}$ with $C_1 = G$, every rational-valued irreducible character of $G$ is
a $\mathbb{Q}$-linear combination of $(1_{C_1})^G$ (in fact equals $(1_G)^G = 1_G$), yet the
trivial subgroup $\bot$ is a cyclic subgroup not conjugate to $C_1$. This illustrates why
Theorem 5 quantifies over all rational-valued characters rather than only irreducible ones. -/
theorem restatement_irreducible_counterexample :
    let G := Multiplicative (ZMod 3)
    let C : Fin 1 → Subgroup G := fun _ ↦ ⊤
    (∀ i, IsCyclic (C i)) ∧
      (∀ χ ∈ irreducibleCharacters ℂ G, IsRationalValued χ →
        ∃ c : Fin 1 → ℚ, χ = (∑ i : Fin 1, (c i : ℂ) • indTrivial (C i)).1) ∧
      ∃ H : Subgroup G, IsCyclic H ∧ ∀ i : Fin 1, ¬ Subgroup.IsConjugate H (C i) := by
  intro G C
  refine ⟨fun _ ↦ inferInstance, fun χ hχ hrat ↦ ?_,
    ⟨⊥, inferInstance, fun _ ↦ Subgroup.not_isConjugate_bot_top⟩⟩
  have hχ_eq : χ = (trivialClassFunction G).1 := by
    obtain ⟨i, hi⟩ := exists_irreducibleCharacter_eq ℂ hχ
    obtain ⟨j, hj⟩ := exists_irreducibleCharacter_eq_one ℂ G
    by_cases hij : i = j
    · subst hij
      ext x
      rw [← hi, hj, trivialClassFunction_apply]
    · exfalso
      have hvirt : χ ∈ virtualCharacters ℂ G := by
        rw [virtualCharacters_eq_closure_irreducibleCharacters]
        exact AddSubgroup.subset_closure hχ
      let g : G := Multiplicative.ofAdd (1 : ZMod 3)
      obtain ⟨m, hm⟩ := exists_intCast_of_mem_virtualCharacters_isRationalValued hvirt hrat g
      have hzpow : Subgroup.zpowers g⁻¹ = Subgroup.zpowers g := Subgroup.zpowers_inv
      have hginv : χ g⁻¹ = (m : ℂ) := by
        rw [apply_eq_of_zpowers_eq_of_isRationalValued hvirt hrat hzpow, hm]
      have h1 : χ 1 = (characterDegree ℂ i : ℂ) := by
        rw [← hi, irreducibleCharacter_one]
      have hG3 : Fintype.card G = 3 := by
        rw [Fintype.card_congr Multiplicative.toAdd]
        exact ZMod.card 3
      let _ : Invertible (Nat.card G : ℂ) :=
        invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      have horth := ClassFunction.characterPairing_ofCharacter_eq_zero
        (irreducibleRepresentation ℂ i) (irreducibleRepresentation ℂ j)
        (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ (Ne.symm hij))
      have hpair_val : ClassFunction.characterPairing
          (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i))
          (ClassFunction.ofCharacter (irreducibleRepresentation ℂ j)) =
          (Nat.card G : ℂ)⁻¹ * ∑ x : G, χ x * 1 := by
        rw [ClassFunction.characterPairing_apply]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hxi : (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i)).1 x = χ x := by
          rw [ClassFunction.ofCharacter_apply, character_irreducibleRepresentation, hi]
        have hxj : (ClassFunction.ofCharacter (irreducibleRepresentation ℂ j)).1 x⁻¹ = 1 := by
          rw [ClassFunction.ofCharacter_apply, character_irreducibleRepresentation, hj]
        rw [hxi, hxj]
      rw [horth] at hpair_val
      have hG_ne : (Nat.card G : ℂ)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      have hsum0 : ∑ x : G, χ x * 1 = 0 := (mul_eq_zero.mp hpair_val.symm).resolve_left hG_ne
      have hsum_univ : (∑ x : G, χ x * 1) = χ 1 + χ g + χ g⁻¹ := by
        let e : Fin 3 ≃ G :=
          { toFun k := Multiplicative.ofAdd (k : ZMod 3)
            invFun x := ⟨(Multiplicative.toAdd x).val, ZMod.val_lt _⟩
            left_inv k := by fin_cases k <;> rfl
            right_inv x := Multiplicative.toAdd.injective (Fin.ext rfl) }
        rw [← e.sum_comp, Fin.sum_univ_three]
        have he0 : e 0 = 1 := rfl
        have he1 : e 1 = g := rfl
        have he2 : e 2 = g⁻¹ := by
          change Multiplicative.ofAdd (2 : ZMod 3) = Multiplicative.ofAdd (-(1 : ZMod 3))
          decide
        rw [he0, he1, he2]
        simp [add_assoc]
      rw [hsum_univ, h1, hm, hginv] at hsum0
      have hd_even : (characterDegree ℂ i : ℤ) + 2 * m = 0 := by
        have hc : (((characterDegree ℂ i : ℤ) + 2 * m : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by
          push_cast
          linear_combination hsum0
        exact Int.cast_injective hc
      have hself := ClassFunction.characterPairing_ofCharacter_self
        (irreducibleRepresentation ℂ i)
      have hself_val : ClassFunction.characterPairing
          (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i))
          (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i)) =
          (Nat.card G : ℂ)⁻¹ * ∑ x : G, χ x * χ x⁻¹ := by
        rw [ClassFunction.characterPairing_apply]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hxi : (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i)).1 x = χ x := by
          rw [ClassFunction.ofCharacter_apply, character_irreducibleRepresentation, hi]
        have hxi' : (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i)).1 x⁻¹ = χ x⁻¹ := by
          rw [ClassFunction.ofCharacter_apply, character_irreducibleRepresentation, hi]
        rw [hxi, hxi']
      rw [hself] at hself_val
      have hcard3 : (Nat.card G : ℂ) = 3 := by
        rw [Nat.card_eq_fintype_card, hG3]
        norm_num
      have hsum_sq : (∑ x : G, χ x * χ x⁻¹) = χ 1 * χ 1 + χ g * χ g⁻¹ + χ g⁻¹ * χ g := by
        let e : Fin 3 ≃ G :=
          { toFun k := Multiplicative.ofAdd (k : ZMod 3)
            invFun x := ⟨(Multiplicative.toAdd x).val, ZMod.val_lt _⟩
            left_inv k := by fin_cases k <;> rfl
            right_inv x := Multiplicative.toAdd.injective (Fin.ext rfl) }
        rw [← e.sum_comp, Fin.sum_univ_three]
        have he0 : e 0 = 1 := rfl
        have he1 : e 1 = g := rfl
        have he2 : e 2 = g⁻¹ := by
          change Multiplicative.ofAdd (2 : ZMod 3) = Multiplicative.ofAdd (-(1 : ZMod 3))
          decide
        rw [he0, he1, he2, inv_one, inv_inv]
      rw [hcard3, hsum_sq, h1, hm, hginv] at hself_val
      have hsq : (characterDegree ℂ i : ℤ) ^ 2 + 2 * m ^ 2 = 3 := by
        have hc : (((characterDegree ℂ i : ℤ) ^ 2 + 2 * m ^ 2 : ℤ) : ℂ) = (3 : ℤ) := by
          push_cast
          linear_combination 3 * hself_val.symm
        exact Int.cast_injective hc
      have : 6 * m ^ 2 = 3 := by nlinarith
      omega
  refine ⟨fun _ ↦ 1, ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Rat.cast_one, one_smul]
  ext x
  rw [hχ_eq, trivialClassFunction_apply, indTrivial_apply]
  let _ : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  let _ : Unique {q : G ⧸ (⊤ : Subgroup G) // x • q = q} :=
    ⟨⟨⟨1, Subsingleton.elim _ _⟩⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  rw [Nat.card_unique, Nat.cast_one]

/-- **Counterexample to the restatement of Artin's theorem without cyclicity of the $C_i$**: on
$G = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ with $C_1, C_2, C_3$ the three
subgroups of order $2$ and $C_4 = G$, every rational-valued character is a $\mathbb{Q}$-linear
combination of the $(1_{C_i})^G$, yet the cyclic subgroup $\bot$ is not conjugate to any $C_i$ (and
$C_4 = G$ is not cyclic). -/
theorem restatement_noncyclic_counterexample :
    let G := Multiplicative (ZMod 2 × ZMod 2)
    let C : Fin 4 → Subgroup G :=
      ![Subgroup.zpowers (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)),
        Subgroup.zpowers (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)),
        Subgroup.zpowers (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)),
        ⊤]
    (∀ χ : ClassFunction ℂ G, IsCharacter χ → IsRationalValued χ.1 →
        ∃ c : Fin 4 → ℚ, χ = ∑ i : Fin 4, (c i : ℂ) • indTrivial (C i)) ∧
      (∃ H : Subgroup G, IsCyclic H ∧ ∀ i : Fin 4, ¬ Subgroup.IsConjugate H (C i)) ∧
      ¬ IsCyclic (C 3) := by
  intro G C
  classical
  let g₀ : G := 1
  let g₁ : G := Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)
  let g₂ : G := Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)
  let g₃ : G := Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)
  have hcardG : Nat.card G = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hzpow2 : ∀ a : G, a ^ (2 : ℤ) = 1 := by
    intro a
    obtain ⟨⟨u, v⟩, rfl⟩ := Multiplicative.ofAdd.surjective a
    fin_cases u <;> fin_cases v <;> decide
  have hmem_zpow (a x : G) : x ∈ Subgroup.zpowers a ↔ x = 1 ∨ x = a := by
    have ha2 : a ^ (2 : ℤ) = 1 := hzpow2 a
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hk with h0 | h1
      · left
        have hk2 : k = 2 * (k / 2) := by omega
        rw [hk2, zpow_mul, ha2, one_zpow]
      · right
        have hk2 : k = 2 * (k / 2) + 1 := by omega
        rw [hk2, zpow_add, zpow_mul, ha2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact ⟨0, zpow_zero a⟩
      · exact ⟨1, zpow_one x⟩
  have hind_comm (H : Subgroup G) (x : G) :
      (indTrivial H).1 x = if x ∈ H then (H.index : ℂ) else 0 := by
    rw [indTrivial_apply]
    by_cases hx : x ∈ H
    · simp only [hx, ↓reduceIte]
      have hfix : ∀ q : G ⧸ H, x • q = q := by
        intro q
        induction q using QuotientGroup.induction_on with
        | H y =>
          change QuotientGroup.mk (x * y) = QuotientGroup.mk y
          rw [QuotientGroup.eq]
          have hinv : (x * y)⁻¹ * y = x⁻¹ := by rw [mul_comm x y, mul_inv_rev]; group
          rw [hinv]
          exact H.inv_mem hx
      let e : {q : G ⧸ H // x • q = q} ≃ (G ⧸ H) :=
        { toFun q := q.1
          invFun q := ⟨q, hfix q⟩
          left_inv _ := rfl
          right_inv _ := rfl }
      rw [Nat.card_congr e, Subgroup.index_eq_card]
    · simp only [hx, ↓reduceIte]
      have hempty : IsEmpty {q : G ⧸ H // x • q = q} := by
        refine ⟨fun ⟨q, hq⟩ ↦ hx ?_⟩
        induction q using QuotientGroup.induction_on with
        | H y =>
          change QuotientGroup.mk (x * y) = QuotientGroup.mk y at hq
          rw [QuotientGroup.eq] at hq
          have hinv : (x * y)⁻¹ * y = x⁻¹ := by rw [mul_comm x y, mul_inv_rev]; group
          rw [hinv] at hq
          exact H.inv_mem_iff.mp hq
      rw [Nat.card_eq_fintype_card, @Fintype.card_eq_zero _ _ hempty, Nat.cast_zero]
  have hord2 (a : G) (ha : a ≠ 1) : Nat.card (Subgroup.zpowers a) = 2 := by
    have ha2 : a ^ 2 = 1 := by simpa using hzpow2 a
    rw [Nat.card_zpowers, orderOf_eq_prime ha2 ha]
  have hg1_ne : g₁ ≠ 1 := by decide
  have hg2_ne : g₂ ≠ 1 := by decide
  have hg3_ne : g₃ ≠ 1 := by decide
  have hidx0 : (C 0).index = 2 := by
    have hmul := (C 0).index_mul_card
    have hc : Nat.card (C 0) = 2 := hord2 g₁ hg1_ne
    rw [hc, hcardG] at hmul
    omega
  have hidx1 : (C 1).index = 2 := by
    have hmul := (C 1).index_mul_card
    have hc : Nat.card (C 1) = 2 := hord2 g₂ hg2_ne
    rw [hc, hcardG] at hmul
    omega
  have hidx2 : (C 2).index = 2 := by
    have hmul := (C 2).index_mul_card
    have hc : Nat.card (C 2) = 2 := hord2 g₃ hg3_ne
    rw [hc, hcardG] at hmul
    omega
  have hidx3 : (C 3).index = 1 := Subgroup.index_top
  refine ⟨fun χ hχ hrat ↦ ?_, ⟨⊥, inferInstance, fun i hconj ↦ ?_⟩, ?_⟩
  · obtain ⟨m₀, hm₀⟩ :=
      exists_intCast_of_mem_virtualCharacters_isRationalValued hχ.mem_virtualCharacters hrat g₀
    obtain ⟨m₁, hm₁⟩ :=
      exists_intCast_of_mem_virtualCharacters_isRationalValued hχ.mem_virtualCharacters hrat g₁
    obtain ⟨m₂, hm₂⟩ :=
      exists_intCast_of_mem_virtualCharacters_isRationalValued hχ.mem_virtualCharacters hrat g₂
    obtain ⟨m₃, hm₃⟩ :=
      exists_intCast_of_mem_virtualCharacters_isRationalValued hχ.mem_virtualCharacters hrat g₃
    let c₃ : ℚ := ((m₁ : ℚ) + m₂ + m₃ - m₀) / 2
    let c₀ : ℚ := ((m₁ : ℚ) - c₃) / 2
    let c₁ : ℚ := ((m₂ : ℚ) - c₃) / 2
    let c₂ : ℚ := ((m₃ : ℚ) - c₃) / 2
    let c : Fin 4 → ℚ := ![c₀, c₁, c₂, c₃]
    refine ⟨c, ?_⟩
    ext x
    rw [Submodule.coe_sum, Finset.sum_apply, Fin.sum_univ_four]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hind_comm]
    have hx_cases : x = g₀ ∨ x = g₂ ∨ x = g₁ ∨ x = g₃ := by
      obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
      fin_cases a <;> fin_cases b
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hx_cases with rfl | rfl | rfl | rfl
    · rw [hm₀]
      have hc0 : g₀ ∈ C 0 := Subgroup.one_mem _
      have hc1 : g₀ ∈ C 1 := Subgroup.one_mem _
      have hc2 : g₀ ∈ C 2 := Subgroup.one_mem _
      have hc3 : g₀ ∈ C 3 := Subgroup.mem_top _
      simp only [hc0, hc1, hc2, hc3, ↓reduceIte, hidx0, hidx1, hidx2, hidx3]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        c₀, c₁, c₂, c₃]
      push_cast
      ring
    · rw [hm₂]
      have hc0 : g₂ ∉ C 0 := by
        change g₂ ∉ Subgroup.zpowers g₁
        rw [hmem_zpow]
        decide
      have hc1 : g₂ ∈ C 1 := Subgroup.mem_zpowers g₂
      have hc2 : g₂ ∉ C 2 := by
        change g₂ ∉ Subgroup.zpowers g₃
        rw [hmem_zpow]
        decide
      have hc3 : g₂ ∈ C 3 := Subgroup.mem_top _
      simp only [hc0, hc1, hc2, hc3, ↓reduceIte, hidx1, hidx3]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        c₀, c₁, c₂, c₃]
      push_cast
      ring
    · rw [hm₁]
      have hc0 : g₁ ∈ C 0 := Subgroup.mem_zpowers g₁
      have hc1 : g₁ ∉ C 1 := by
        change g₁ ∉ Subgroup.zpowers g₂
        rw [hmem_zpow]
        decide
      have hc2 : g₁ ∉ C 2 := by
        change g₁ ∉ Subgroup.zpowers g₃
        rw [hmem_zpow]
        decide
      have hc3 : g₁ ∈ C 3 := Subgroup.mem_top _
      simp only [hc0, hc1, hc2, hc3, ↓reduceIte, hidx0, hidx3]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        c₀, c₁, c₂, c₃]
      push_cast
      ring
    · rw [hm₃]
      have hc0 : g₃ ∉ C 0 := by
        change g₃ ∉ Subgroup.zpowers g₁
        rw [hmem_zpow]
        decide
      have hc1 : g₃ ∉ C 1 := by
        change g₃ ∉ Subgroup.zpowers g₂
        rw [hmem_zpow]
        decide
      have hc2 : g₃ ∈ C 2 := Subgroup.mem_zpowers g₃
      have hc3 : g₃ ∈ C 3 := Subgroup.mem_top _
      simp only [hc0, hc1, hc2, hc3, ↓reduceIte, hidx2, hidx3]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        c₀, c₁, c₂, c₃]
      push_cast
      ring
  · have hcard := hconj.card_eq
    have hbot : Nat.card (⊥ : Subgroup G) = 1 := Nat.card_unique
    fin_cases i
    · have hc0 : Nat.card (C 0) = 2 := hord2 g₁ hg1_ne
      dsimp at hcard
      omega
    · have hc1 : Nat.card (C 1) = 2 := hord2 g₂ hg2_ne
      dsimp at hcard
      omega
    · have hc2 : Nat.card (C 2) = 2 := hord2 g₃ hg3_ne
      dsimp at hcard
      omega
    · exact Subgroup.not_isConjugate_bot_top hconj
  · intro hcyc
    obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hcard_a : Nat.card (Subgroup.zpowers (a : G)) = 4 := by
      have h1 : (Subgroup.zpowers a).map (C 3).subtype = Subgroup.zpowers (a : G) := by
        ext y; simp [Subgroup.mem_zpowers_iff]
      rw [← h1, ha, Subgroup.map_top, (C 3).range_subtype]
      change Nat.card (⊤ : Subgroup G) = 4
      rw [Subgroup.card_top]
      exact hcardG
    have ha2 : (a : G) ^ 2 = 1 := by simpa using hzpow2 (a : G)
    have hle : orderOf (a : G) ≤ 2 := orderOf_le_of_pow_eq_one (by decide) ha2
    rw [Nat.card_zpowers] at hcard_a
    omega

end IllustrativeCounterexamples

section IntendedDomainWitness

/-- Non-degenerate intended-domain witness on $S_3 \simeq D_3$: `DihedralGroup 3` has
3 conjugacy classes of cyclic subgroups (`⊥`, `⟨sr 0⟩`, `⟨r 1⟩`), so `rationalCharacterSpan` has
dimension `3` and `(1_{C_i})^G` forms a basis. -/
theorem dihedral3_rationalCharacterSpan_witness :
    let G := DihedralGroup 3
    let C : Fin 3 → Subgroup G :=
      ![⊥, Subgroup.zpowers (DihedralGroup.sr 0), Subgroup.zpowers (DihedralGroup.r 1)]
    (∀ i, IsCyclic (C i)) ∧
      (LinearIndependent ℂ (fun i : Fin 3 ↦ indTrivial (C i)) ∧
        Submodule.span ℂ (Set.range (fun i : Fin 3 ↦ indTrivial (C i))) =
          rationalCharacterSpan G) ∧
      Module.finrank ℂ (rationalCharacterSpan G) = 3 := by
  intro G C
  have hC : ∀ i, IsCyclic (C i) := by
    intro i
    fin_cases i
    · change IsCyclic (⊥ : Subgroup G); infer_instance
    · change IsCyclic (Subgroup.zpowers (DihedralGroup.sr 0)); infer_instance
    · change IsCyclic (Subgroup.zpowers (DihedralGroup.r 1)); infer_instance
  have hconj_zpow (a b c : G) (hab : a * b * a⁻¹ = c) :
      MulAut.conj a • Subgroup.zpowers b = Subgroup.zpowers c := by
    ext y
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have hinv : (MulAut.conj a)⁻¹ • y = a⁻¹ * y * a := by simp [MulAut.smul_def]
    rw [hinv, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
    refine exists_congr fun m ↦ ?_
    have hpow : a * b ^ m * a⁻¹ = c ^ m := by
      rw [← hab]
      simp
    constructor
    · intro hm; rw [← hpow, hm]; group
    · intro hm; rw [← hm, ← hpow]; group
  have hcov : ∀ H : Subgroup G, IsCyclic H → ∃ i : Fin 3, Subgroup.IsConjugate H (C i) := by
    intro H hH
    obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hH
    have hH_eq : H = Subgroup.zpowers (x : G) := by
      have h1 : (Subgroup.zpowers x).map H.subtype = Subgroup.zpowers (x : G) := by
        ext y; simp [Subgroup.mem_zpowers_iff]
      rw [← h1, hx, Subgroup.map_top, H.range_subtype]
    rw [hH_eq]
    cases hxval : (x : G) with
    | r k =>
      fin_cases k
      · refine ⟨0, Subgroup.isConjugate_iff.mpr ⟨1, ?_⟩⟩
        change MulAut.conj 1 • Subgroup.zpowers (DihedralGroup.r (0 : ZMod 3)) = C 0
        rw [map_one MulAut.conj, one_smul]
        change Subgroup.zpowers (1 : G) = ⊥
        simp
      · refine ⟨2, Subgroup.isConjugate_iff.mpr ⟨1, ?_⟩⟩
        change MulAut.conj 1 • Subgroup.zpowers (DihedralGroup.r (1 : ZMod 3)) = C 2
        rw [map_one MulAut.conj, one_smul]
        rfl
      · refine ⟨2, Subgroup.isConjugate_iff.mpr ⟨1, ?_⟩⟩
        change MulAut.conj 1 • Subgroup.zpowers (DihedralGroup.r (2 : ZMod 3)) = C 2
        rw [map_one MulAut.conj, one_smul,
          show (DihedralGroup.r (2 : ZMod 3) : G) = (DihedralGroup.r 1)⁻¹ from rfl,
          Subgroup.zpowers_inv]
        rfl
    | sr k =>
      fin_cases k
      · refine ⟨1, Subgroup.isConjugate_iff.mpr ⟨1, ?_⟩⟩
        change MulAut.conj 1 • Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 3)) = C 1
        rw [map_one MulAut.conj, one_smul]
        rfl
      · refine ⟨1, Subgroup.isConjugate_iff.mpr ⟨DihedralGroup.r 2, ?_⟩⟩
        change MulAut.conj (DihedralGroup.r 2) • Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 3)) =
          Subgroup.zpowers (DihedralGroup.sr 0)
        exact hconj_zpow _ _ _ (by decide)
      · refine ⟨1, Subgroup.isConjugate_iff.mpr ⟨DihedralGroup.r 1, ?_⟩⟩
        change MulAut.conj (DihedralGroup.r 1) • Subgroup.zpowers (DihedralGroup.sr (2 : ZMod 3)) =
          Subgroup.zpowers (DihedralGroup.sr 0)
        exact hconj_zpow _ _ _ (by decide)
  have hpair : Pairwise (fun i j : Fin 3 ↦ ¬ Subgroup.IsConjugate (C i) (C j)) := by
    have h0 : Nat.card (C 0) = 1 := by
      rw [show C 0 = ⊥ from rfl]
      exact Nat.card_unique
    have h1 : Nat.card (C 1) = 2 := by
      rw [show C 1 = Subgroup.zpowers (DihedralGroup.sr 0) from rfl, Nat.card_zpowers,
        DihedralGroup.orderOf_sr]
    have h2 : Nat.card (C 2) = 3 := by
      rw [show C 2 = Subgroup.zpowers (DihedralGroup.r 1) from rfl, Nat.card_zpowers]
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact orderOf_eq_prime (by decide) (by decide)
    intro i j hij hconj
    have hcard := hconj.card_eq
    fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp at hcard <;> omega
  have hbasis := (indTrivial_isBasis_iff C hC).mpr ⟨hcov, hpair⟩
  refine ⟨hC, hbasis, ?_⟩
  let v : Fin 3 → rationalCharacterSpan G :=
    fun i ↦ ⟨indTrivial (C i), indTrivial_mem_rationalCharacterSpan (C i)⟩
  have hfin := Module.finrank_eq_card_basis (Module.Basis.mk
    (v := v)
    (LinearIndependent.of_comp (rationalCharacterSpan G).subtype hbasis.1)
    (by
      rw [top_le_iff]
      refine Submodule.eq_top_iff'.mpr fun ⟨x, hx⟩ ↦ ?_
      have hx' : x ∈ Submodule.span ℂ (Set.range (fun i : Fin 3 ↦ indTrivial (C i))) :=
        hbasis.2 ▸ hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx'
      obtain ⟨c, hc⟩ := hx'
      have hsub : (⟨x, hx⟩ : rationalCharacterSpan G) = ∑ i : Fin 3, c i • v i :=
        Subtype.ext (by simpa [v, Submodule.coe_sum] using hc.symm)
      rw [hsub]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  rw [Fintype.card_fin] at hfin
  exact hfin

end IntendedDomainWitness

end Papers.arxiv_2601_12185
