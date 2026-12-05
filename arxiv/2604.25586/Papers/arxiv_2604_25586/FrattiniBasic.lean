module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Nilpotency and
   Frattini theory for transposed Poisson algebras", arXiv:2604.25586 (v2),
   https://arxiv.org/abs/2604.25586, DOI: https://doi.org/10.1142/s0219498828500144. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.25586/README.md.
-/

public import Papers.arxiv_2604_25586.NilpotentRadicals
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Frattini Subalgebras and Frattini Ideals of Transposed Poisson Algebras

This module formalizes Section 4.1 and Lemma 4.17 (`\label{Frattiniideallem1}`) of Jin and Hong
(`arXiv:2604.25586v2`) under standard Lean axioms: existence of maximal subalgebras, upper and
lower bounds for the Frattini subalgebra `F(P)` and Frattini ideal `φ(P)`, associative nilpotency
of subideals modulo `F(P)`, associative nilpotency of `φ(P)`, and subalgebra monotonicity of ideals
inside Frattini subalgebras.

## Main declarations

- `Papers.«arxiv-2604.25586».exists_coatom_ge_of_lt_top`: every proper subalgebra of a
  finite-dimensional dialgebra is contained in a maximal subalgebra.
- `Papers.«arxiv-2604.25586».spanSingletonSubalgebra`,
  `Papers.«arxiv-2604.25586».exists_one_dim_subalgebra_of_isAssocNilpotent`,
  `Papers.«arxiv-2604.25586».exists_one_dim_subalgebra_of_not_isAssocNilpotent`,
  `Papers.«arxiv-2604.25586».exists_nontrivial_coatom_of_one_lt_finrank`: Remark 4.2 (L742–744).
- `Papers.«arxiv-2604.25586».frattiniSubalgebra_le_derived`,
  `Papers.«arxiv-2604.25586».frattiniIdeal_le_derived`,
  `Papers.«arxiv-2604.25586».maxIdealInf_le_derived`,
  `Papers.«arxiv-2604.25586».eq_top_of_sup_frattiniSubalgebra_eq_top`,
  `Papers.«arxiv-2604.25586».not_le_frattiniSubalgebra_iff_exists_lt_top_sup_eq_top`: Proposition
  4.3 (`\label{Fpro1}`).
- `Papers.«arxiv-2604.25586».annihilator_inf_derived_le_frattiniSubalgebra`: Proposition 4.4
  (`\label{F(P)lower bounds}`).
- `Papers.«arxiv-2604.25586».isAssocNilpotent_of_isSubideal_quotient`: Lemma 4.6
  (`\label{Frattiniideallem}`).
- `Papers.«arxiv-2604.25586».isAssocNilpotent_frattiniIdeal`: Theorem 4.7
  (`\label{Frattiniidealthm}`).
- `Papers.«arxiv-2604.25586».le_frattiniSubalgebra_of_ideal_le_subalgebra_frattini`: Lemma 4.17
  (`\label{Frattiniideallem1}`, repaired under finite-dimensionality).

## Source correspondence

From `Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v2`, §4.1, §4.2):
- Remark 4.2 (L742–744): `exists_one_dim_subalgebra_of_isAssocNilpotent`,
  `exists_one_dim_subalgebra_of_not_isAssocNilpotent`,
  `exists_nontrivial_coatom_of_one_lt_finrank`.
- Proposition `\label{Fpro1}` (L748–756): `frattiniSubalgebra_le_derived`,
  `frattiniIdeal_le_derived`, `maxIdealInf_le_derived`,
  `eq_top_of_sup_frattiniSubalgebra_eq_top`,
  `not_le_frattiniSubalgebra_iff_exists_lt_top_sup_eq_top`.
- Proposition `\label{F(P)lower bounds}` (L764–766):
  `annihilator_inf_derived_le_frattiniSubalgebra`.
- Lemma `\label{Frattiniideallem}` (L789–791): `isAssocNilpotent_of_isSubideal_quotient`.
- Theorem `\label{Frattiniidealthm}` (L809–811): `isAssocNilpotent_frattiniIdeal`.
- Lemma `\label{Frattiniideallem1}` (L930–932):
  `le_frattiniSubalgebra_of_ideal_le_subalgebra_frattini`.

## Formalization notes

Parts `(c)` and `(d)` of Proposition `\label{Fpro1}` (L753–755) and Lemma
`\label{Frattiniideallem1}` (L930–932) require `[FiniteDimensional K P]` (infinite-dimensional
counterexamples are proved in `Papers/arxiv-2604.25586/Counterexamples.lean`). Parts `(a)` and
`(b)` of Proposition `\label{Fpro1}` and Proposition `\label{F(P)lower bounds}` hold in arbitrary
dimension.
-/

@[expose] public section

namespace Papers.arxiv_2604_25586

/-! ### 1. Coatomicity and Remark 4.2 (Existence of Maximal Subalgebras) -/

section MaximalSubalgebraExistence

/-- In a finite-dimensional dialgebra `(P, M, B)` over a field `K`, every proper subalgebra `A < ⊤`
is contained in a maximal subalgebra `C`. -/
theorem exists_coatom_ge_of_lt_top {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
    [FiniteDimensional K P] {M B : P →ₗ[K] P →ₗ[K] P}
    {A : DialgebraSubalgebra M B} (hA : A < ⊤) :
    ∃ C : DialgebraSubalgebra M B, IsCoatom C ∧ A ≤ C := by
  classical
  have hA_lt_sub : A.toSubmodule < ⊤ := by
    rw [← DialgebraSubalgebra.toSubmodule_top]
    exact hA
  have hA_dim_lt : Module.finrank K ↥A.toSubmodule < Module.finrank K P := by
    have := Submodule.finrank_lt_finrank_of_lt hA_lt_sub
    rwa [finrank_top] at this
  let S : Finset ℕ := (Finset.range (Module.finrank K P)).filter fun d ↦
    ∃ C : DialgebraSubalgebra M B,
      A ≤ C ∧ C < ⊤ ∧ Module.finrank K ↥C.toSubmodule = d
  have hS_ne : S.Nonempty :=
    ⟨Module.finrank K ↥A.toSubmodule, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hA_dim_lt, A, le_rfl, hA, rfl⟩⟩
  rcases (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2 with ⟨C, hAC, hC_lt, hC_dim⟩
  refine ⟨C, ⟨hC_lt.ne, fun T hCT ↦ ?_⟩, hAC⟩
  by_contra hT_ne
  have hT_lt : T < ⊤ := lt_top_iff_ne_top.mpr hT_ne
  have hT_sub_lt : T.toSubmodule < ⊤ := by
    rw [← DialgebraSubalgebra.toSubmodule_top]
    exact hT_lt
  have hT_dim_lt : Module.finrank K ↥T.toSubmodule < Module.finrank K P := by
    have := Submodule.finrank_lt_finrank_of_lt hT_sub_lt
    rwa [finrank_top] at this
  have hT_mem : Module.finrank K ↥T.toSubmodule ∈ S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hT_dim_lt, T, hAC.trans hCT.le, hT_lt, rfl⟩
  have hgt : S.max' hS_ne < Module.finrank K ↥T.toSubmodule := by
    rw [← hC_dim]
    exact Submodule.finrank_lt_finrank_of_lt hCT
  exact Nat.not_lt_of_ge (Finset.le_max' S _ hT_mem) hgt

/-- One-dimensional subalgebra `K ∙ x` generated by an element `x` satisfying `x * x ∈ K ∙ x` in a
transposed Poisson algebra `(P, ·, B)`. -/
def spanSingletonSubalgebra {K P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
    [IsScalarTower K P P] [SMulCommClass K P P] {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (x : P) (hx : x * x ∈ (K ∙ x)) :
    DialgebraSubalgebra (LinearMap.mul K P) B where
  toSubmodule := K ∙ x
  mul_mem' {u v} hu hv := by
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
    change (a • x) * (b • x) ∈ K ∙ x
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    exact (K ∙ x).smul_mem (a * b) hx
  br_mem' {u v} hu hv := by
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
    rw [map_smul, map_smul, LinearMap.smul_apply, hB.apply_self x, smul_zero, smul_zero]
    exact (K ∙ x).zero_mem

/-- Underlying submodule of `spanSingletonSubalgebra` is `K ∙ x`. -/
@[simp]
theorem toSubmodule_spanSingletonSubalgebra {K P : Type*} [CommRing K] [NonUnitalCommRing P]
    [Module K P] [IsScalarTower K P P] [SMulCommClass K P P] {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (x : P) (hx : x * x ∈ (K ∙ x)) :
    (spanSingletonSubalgebra hB x hx).toSubmodule = K ∙ x :=
  rfl

/-- **Remark 4.2 (part 1)** (`Jin_Hong_4_27__arxiv.tex:L742-744`): if `(P, ·)` is associative
nilpotent and nontrivial, then `(P, ·, B)` contains a `1`-dimensional subalgebra spanned by an
element of `Ann_A(P)`. -/
theorem exists_one_dim_subalgebra_of_isAssocNilpotent {K P : Type*} [Field K]
    [NonUnitalCommRing P] [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    [Nontrivial P] {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hA : IsAssocNilpotent K (⊤ : Submodule K P)) :
    ∃ (x : P) (L : DialgebraSubalgebra (LinearMap.mul K P) B),
      x ∈ annA K ⊤ ∧ x ≠ 0 ∧ L.toSubmodule = K ∙ x ∧ Module.finrank K ↥L.toSubmodule = 1 := by
  classical
  have hex : ∃ m : ℕ, assocLowerCentralSeries K (⊤ : Submodule K P) m = ⊥ :=
    isAssocNilpotent_iff.mp hA
  let k := Nat.find hex
  have hk_spec : assocLowerCentralSeries K (⊤ : Submodule K P) k = ⊥ := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk0
    have htop_ne : assocLowerCentralSeries K (⊤ : Submodule K P) 0 ≠ ⊥ := by
      rw [assocLowerCentralSeries_zero]
      exact top_ne_bot
    exact htop_ne (hkeq ▸ hk_spec)
  have hprev_ne : assocLowerCentralSeries K (⊤ : Submodule K P) (k - 1) ≠ ⊥ :=
    Nat.find_min hex (Nat.sub_lt hk_pos Nat.zero_lt_one)
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hprev_ne
  have hx_ann : x ∈ annA K ⊤ := by
    rw [mem_annA]
    intro u _
    rw [mul_comm]
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk_pos
    have hux : u * x ∈ assocLowerCentralSeries K (⊤ : Submodule K P) k := by
      rw [← hk_eq, assocLowerCentralSeries_succ]
      exact apply_mem_bilinSpan trivial hx_mem
    rw [hk_spec] at hux
    exact (Submodule.mem_bot K).mp hux
  have hxx : x * x ∈ (K ∙ x) := by
    rw [(mem_annA.mp hx_ann) x trivial]
    exact (K ∙ x).zero_mem
  refine ⟨x, spanSingletonSubalgebra hB x hxx, hx_ann, hx_ne, rfl, ?_⟩
  exact finrank_span_singleton hx_ne

/-- **Remark 4.2 (part 2)** (`Jin_Hong_4_27__arxiv.tex:L742-744`): if `(P, ·)` is finite-dimensional
and not associative nilpotent, then `(P, ·, B)` contains a `1`-dimensional subalgebra spanned by a
nonzero idempotent of `(P, ·)`. -/
theorem exists_one_dim_subalgebra_of_not_isAssocNilpotent {K P : Type*} [Field K]
    [NonUnitalCommRing P] [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    [FiniteDimensional K P] {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hnot : ¬ IsAssocNilpotent K (⊤ : Submodule K P)) :
    ∃ (e : P) (L : DialgebraSubalgebra (LinearMap.mul K P) B),
      IsIdempotentElem e ∧ e ≠ 0 ∧ L.toSubmodule = K ∙ e ∧ Module.finrank K ↥L.toSubmodule = 1 := by
  obtain ⟨e, he_idem, he_ne⟩ := exists_nonzero_idempotent_of_not_isAssocNilpotent hnot
  have hee : e * e ∈ (K ∙ e) := by
    rw [he_idem.eq]
    exact Submodule.mem_span_singleton_self e
  exact ⟨e, spanSingletonSubalgebra hB e hee, he_idem, he_ne, rfl, finrank_span_singleton he_ne⟩

/-- **Remark 4.2 (part 3)** (`Jin_Hong_4_27__arxiv.tex:L742-744`): every finite-dimensional
transposed Poisson algebra of dimension strictly greater than `1` possesses a nontrivial maximal
subalgebra (`M ≠ ⊥` and `IsCoatom M`). -/
theorem exists_nontrivial_coatom_of_one_lt_finrank {K P : Type*} [Field K]
    [NonUnitalCommRing P] [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    [FiniteDimensional K P] {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hdim : 1 < Module.finrank K P) :
    ∃ M : DialgebraSubalgebra (LinearMap.mul K P) B, IsCoatom M ∧ M ≠ ⊥ := by
  have _ : Nontrivial P := Module.nontrivial_of_finrank_pos (R := K) (Nat.zero_lt_of_lt hdim)
  have hex_L : ∃ L : DialgebraSubalgebra (LinearMap.mul K P) B,
      Module.finrank K ↥L.toSubmodule = 1 := by
    by_cases hA : IsAssocNilpotent K (⊤ : Submodule K P)
    · obtain ⟨_, L, _, _, _, hLdim⟩ := exists_one_dim_subalgebra_of_isAssocNilpotent hB hA
      exact ⟨L, hLdim⟩
    · obtain ⟨_, L, _, _, _, hLdim⟩ := exists_one_dim_subalgebra_of_not_isAssocNilpotent hB hA
      exact ⟨L, hLdim⟩
  obtain ⟨L, hL_dim⟩ := hex_L
  have hL_lt : L < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    rw [htop, DialgebraSubalgebra.toSubmodule_top, finrank_top] at hL_dim
    omega
  have hL_ne_bot : L ≠ ⊥ := by
    intro hbot
    rw [hbot, DialgebraSubalgebra.toSubmodule_bot, finrank_bot] at hL_dim
    omega
  obtain ⟨M, hM_coatom, hLM⟩ := exists_coatom_ge_of_lt_top hL_lt
  refine ⟨M, hM_coatom, fun hM_bot ↦ hL_ne_bot ?_⟩
  exact eq_bot_iff.mpr (hLM.trans hM_bot.le)

end MaximalSubalgebraExistence

/-! ### 2. Basic Frattini Properties (Propositions 4.3 and 4.4) -/

section FrattiniBounds

/-- Helper: if `x ∉ lowerCentralSeries M B ⊤ 1`, there exists a codimension-1 subspace containing
`lowerCentralSeries M B ⊤ 1` and omitting `x`, which is both a maximal subalgebra and a maximal
ideal of `(P, M, B)`. -/
private lemma exists_codim_one_ideal_omitting {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
    (M B : P →ₗ[K] P →ₗ[K] P) {x : P} (hx : x ∉ lowerCentralSeries M B ⊤ 1) :
    ∃ I : DialgebraIdeal M B,
      IsCoatom I ∧ IsCoatom I.toSubalgebra ∧ x ∉ I := by
  set U := lowerCentralSeries M B ⊤ 1
  have hq_ne : U.mkQ x ≠ 0 := fun h0 ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact hx h0
  obtain ⟨W, hW_compl⟩ := Submodule.exists_isCompl (K ∙ U.mkQ x)
  let V : Submodule K P := W.comap U.mkQ
  have hU_le_V : U ≤ V := by
    intro u hu
    change U.mkQ u ∈ W
    have hu0 : U.mkQ u = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hu
    rw [hu0]
    exact W.zero_mem
  have hx_not_V : x ∉ V := by
    intro hxV
    have hmem : U.mkQ x ∈ (K ∙ U.mkQ x) ⊓ W :=
      ⟨Submodule.mem_span_singleton_self _, hxV⟩
    rw [hW_compl.inf_eq_bot] at hmem
    exact hq_ne ((Submodule.mem_bot K).mp hmem)
  have hV_coatom : ∀ T : Submodule K P, V < T → T = ⊤ := by
    intro T hVT
    have hex_y : ∃ y ∈ T, y ∉ V := by
      by_contra hall
      push Not at hall
      exact hVT.ne (le_antisymm hVT.le hall)
    obtain ⟨y, hyT, hyV⟩ := hex_y
    have hy_sup : U.mkQ y ∈ (K ∙ U.mkQ x) ⊔ W :=
      hW_compl.sup_eq_top ▸ trivial
    rcases Submodule.mem_sup.mp hy_sup with ⟨k, hk, w, hw, hkw⟩
    rcases Submodule.mem_span_singleton.mp hk with ⟨c, rfl⟩
    have hc_ne : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, zero_add] at hkw
      exact hyV (show U.mkQ y ∈ W from hkw ▸ hw)
    have hdiff_V : y - c • x ∈ V := by
      change U.mkQ (y - c • x) ∈ W
      rw [map_sub, map_smul]
      have hw_eq : U.mkQ y - c • U.mkQ x = w := (eq_sub_of_add_eq' hkw).symm
      rw [hw_eq]
      exact hw
    have hxT : x ∈ T := by
      have hcx : c • x ∈ T := by
        have heq : c • x = y - (y - c • x) := by abel
        rw [heq]
        exact T.sub_mem hyT (hVT.le hdiff_V)
      have := T.smul_mem c⁻¹ hcx
      rwa [inv_smul_smul₀ hc_ne] at this
    ext z
    simp only [Submodule.mem_top, iff_true]
    have hz_sup : U.mkQ z ∈ (K ∙ U.mkQ x) ⊔ W :=
      hW_compl.sup_eq_top ▸ trivial
    rcases Submodule.mem_sup.mp hz_sup with ⟨k₂, hk₂, w₂, hw₂, hkw₂⟩
    rcases Submodule.mem_span_singleton.mp hk₂ with ⟨d, rfl⟩
    have hdiff₂_V : z - d • x ∈ V := by
      change U.mkQ (z - d • x) ∈ W
      rw [map_sub, map_smul]
      have hw₂_eq : U.mkQ z - d • U.mkQ x = w₂ := (eq_sub_of_add_eq' hkw₂).symm
      rw [hw₂_eq]
      exact hw₂
    have heq_z : z = (z - d • x) + d • x := by abel
    rw [heq_z]
    exact T.add_mem (hVT.le hdiff₂_V) (T.smul_mem d hxT)
  have hM_le_U : bilinSpan M ⊤ ⊤ ≤ U := by
    dsimp only [U]
    rw [lowerCentralSeries_one]
    exact le_sup_left
  have hB_le_U : bilinSpan B ⊤ ⊤ ≤ U := by
    dsimp only [U]
    rw [lowerCentralSeries_one]
    exact le_sup_right
  let I : DialgebraIdeal M B :=
    { toSubmodule := V
      mul_mem_left' := fun p {v} _ ↦ hU_le_V (hM_le_U (apply_mem_bilinSpan trivial trivial))
      mul_mem_right' := fun {v} p _ ↦ hU_le_V (hM_le_U (apply_mem_bilinSpan trivial trivial))
      br_mem_left' := fun p {v} _ ↦ hU_le_V (hB_le_U (apply_mem_bilinSpan trivial trivial))
      br_mem_right' := fun {v} p _ ↦ hU_le_V (hB_le_U (apply_mem_bilinSpan trivial trivial)) }
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ hx_not_V (by
    change x ∈ I
    rw [htop]
    exact DialgebraIdeal.mem_top x)
  have hI_sub_ne_top : I.toSubalgebra ≠ ⊤ := fun htop ↦ hx_not_V (by
    change x ∈ I.toSubalgebra
    rw [htop]
    exact DialgebraSubalgebra.mem_top x)
  refine ⟨I, ⟨hI_ne_top, fun J hIJ ↦ ?_⟩, ⟨hI_sub_ne_top, fun A hIA ↦ ?_⟩, hx_not_V⟩
  · apply DialgebraIdeal.toSubmodule_injective
    rw [DialgebraIdeal.toSubmodule_top]
    exact hV_coatom J.toSubmodule hIJ
  · apply DialgebraSubalgebra.toSubmodule_injective
    rw [DialgebraSubalgebra.toSubmodule_top]
    exact hV_coatom A.toSubmodule hIA

/-- **Proposition 4.3 (a, part 1) (`\label{Fpro1}`, `\label{upper bound}`,
`Jin_Hong_4_27__arxiv.tex:L751`)**: for any dialgebra `(P, M, B)` over a field `K`,
`F(P) ⊆ P^1`. -/
theorem frattiniSubalgebra_le_derived {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
    (M B : P →ₗ[K] P →ₗ[K] P) :
    (frattiniSubalgebra M B).toSubmodule ≤ lowerCentralSeries M B ⊤ 1 := by
  intro x hx
  by_contra hx_not
  obtain ⟨I, _, hA_coatom, hx_not_I⟩ := exists_codim_one_ideal_omitting M B hx_not
  have hxI : x ∈ I.toSubalgebra := (mem_frattiniSubalgebra.mp hx) I.toSubalgebra hA_coatom
  exact hx_not_I (DialgebraIdeal.mem_toSubalgebra.mp hxI)

/-- **Proposition 4.3 (a, part 2) (`\label{Fpro1}`, `\label{upper bound}`,
`Jin_Hong_4_27__arxiv.tex:L751`)**: for any dialgebra `(P, M, B)` over a field `K`,
`φ(P) ⊆ P^1`. -/
theorem frattiniIdeal_le_derived {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
    (M B : P →ₗ[K] P →ₗ[K] P) :
    (frattiniIdeal M B).toSubmodule ≤ lowerCentralSeries M B ⊤ 1 := by
  have h1 : (frattiniIdeal M B).toSubmodule ≤ (frattiniSubalgebra M B).toSubmodule := by
    rw [← DialgebraIdeal.toSubalgebra_toSubmodule]
    exact frattiniIdeal_le_frattiniSubalgebra M B
  exact h1.trans (frattiniSubalgebra_le_derived M B)

/-- **Proposition 4.3 (b) (`\label{Fpro1}`, `Jin_Hong_4_27__arxiv.tex:L752`)**: for any dialgebra
`(P, M, B)` over a field `K`, `J(P) ⊆ P^1`. -/
theorem maxIdealInf_le_derived {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
    (M B : P →ₗ[K] P →ₗ[K] P) :
    (maxIdealInf M B).toSubmodule ≤ lowerCentralSeries M B ⊤ 1 := by
  intro x hx
  by_contra hx_not
  obtain ⟨I, hI_coatom, _, hx_not_I⟩ := exists_codim_one_ideal_omitting M B hx_not
  exact hx_not_I ((mem_maxIdealInf.mp hx) I hI_coatom)

/-- **Proposition 4.3 (c, repaired) (`\label{Fpro1}`, `Jin_Hong_4_27__arxiv.tex:L753`)**: in a
finite-dimensional dialgebra `(P, M, B)` over a field `K`, if `A + F(P) = P`, then `A = P`. -/
theorem eq_top_of_sup_frattiniSubalgebra_eq_top {K P : Type*} [Field K] [AddCommGroup P]
    [Module K P] [FiniteDimensional K P] {M B : P →ₗ[K] P →ₗ[K] P}
    {A : DialgebraSubalgebra M B} (h : A ⊔ frattiniSubalgebra M B = ⊤) :
    A = ⊤ := by
  by_contra hne
  obtain ⟨C, hC_coatom, hAC⟩ := exists_coatom_ge_of_lt_top (lt_top_iff_ne_top.mpr hne)
  have hFC : frattiniSubalgebra M B ≤ C := by
    rw [frattiniSubalgebra_def]
    exact sInf_le hC_coatom
  have htop_le : (⊤ : DialgebraSubalgebra M B) ≤ C := by
    rw [← h]
    exact sup_le hAC hFC
  exact hC_coatom.1 (top_le_iff.mp htop_le)

/-- **Proposition 4.3 (d, repaired) (`\label{Fpro1}`, `Jin_Hong_4_27__arxiv.tex:L754`)**: in a
finite-dimensional dialgebra `(P, M, B)` over a field `K`, an ideal `A` satisfies `A ≰ F(P)` iff
there exists a proper subalgebra `B' < ⊤` with `A + B' = P`. -/
theorem not_le_frattiniSubalgebra_iff_exists_lt_top_sup_eq_top {K P : Type*} [Field K]
    [AddCommGroup P] [Module K P] [FiniteDimensional K P] {M B : P →ₗ[K] P →ₗ[K] P}
    (A : DialgebraIdeal M B) :
    ¬ A.toSubalgebra ≤ frattiniSubalgebra M B ↔
      ∃ B' : DialgebraSubalgebra M B, B' < ⊤ ∧ A.toSubalgebra ⊔ B' = ⊤ := by
  constructor
  · intro hnot
    have hex : ∃ x ∈ A, x ∉ frattiniSubalgebra M B := by
      by_contra hall
      push Not at hall
      exact hnot fun x hx ↦ hall x (DialgebraIdeal.mem_toSubalgebra.mp hx)
    obtain ⟨x, hxA, hxF⟩ := hex
    rw [mem_frattiniSubalgebra] at hxF
    push Not at hxF
    obtain ⟨C, hC_coatom, hxC⟩ := hxF
    refine ⟨C, lt_top_iff_ne_top.mpr hC_coatom.1, hC_coatom.2 _ ?_⟩
    refine lt_of_le_of_ne le_sup_right fun heq ↦ hxC ?_
    rw [heq]
    exact (le_sup_left : A.toSubalgebra ≤ A.toSubalgebra ⊔ C)
      (DialgebraIdeal.mem_toSubalgebra.mpr hxA)
  · rintro ⟨B', hB'_lt, hsup⟩ hle
    have hBF : B' ⊔ frattiniSubalgebra M B = ⊤ := by
      refine top_le_iff.mp ?_
      rw [← hsup, sup_comm]
      exact sup_le le_sup_left (hle.trans le_sup_right)
    exact hB'_lt.ne (eq_top_of_sup_frattiniSubalgebra_eq_top hBF)

/-- **Proposition 4.4 (`\label{F(P)lower bounds}`, `Jin_Hong_4_27__arxiv.tex:L764-766`)**: for any
dialgebra `(P, M, B)` (in particular, any transposed Poisson algebra), `Ann_P(P) ∩ P^1 ⊆ F(P)`. -/
theorem annihilator_inf_derived_le_frattiniSubalgebra {K P : Type*} [CommRing K] [AddCommGroup P]
    [Module K P] (M B : P →ₗ[K] P →ₗ[K] P) :
    annihilator M B ⊤ ⊓ lowerCentralSeries M B ⊤ 1 ≤ (frattiniSubalgebra M B).toSubmodule := by
  rintro x ⟨hx_ann, hx_der⟩
  rw [DialgebraSubalgebra.mem_toSubmodule, mem_frattiniSubalgebra]
  intro C hC_coatom
  by_contra hxC
  have hZ_span : ∀ z ∈ (K ∙ x), ∀ p : P,
      M z p = 0 ∧ M p z = 0 ∧ B z p = 0 ∧ B p z = 0 := by
    intro z hz p
    rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
    have hxp := (mem_annihilator.mp hx_ann) p trivial
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [map_smul, LinearMap.smul_apply, hxp.1, smul_zero]
    · rw [map_smul, hxp.2.1, smul_zero]
    · rw [map_smul, LinearMap.smul_apply, hxp.2.2.1, smul_zero]
    · rw [map_smul, hxp.2.2.2, smul_zero]
  let C' : DialgebraSubalgebra M B :=
    { toSubmodule := C.toSubmodule ⊔ (K ∙ x)
      mul_mem' := fun {u v} hu hv ↦ by
        rcases Submodule.mem_sup.mp hu with ⟨c₁, hc₁, z₁, hz₁, rfl⟩
        rcases Submodule.mem_sup.mp hv with ⟨c₂, hc₂, z₂, hz₂, rfl⟩
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
        rw [(hZ_span z₂ hz₂ c₁).2.1, (hZ_span z₁ hz₁ c₂).1, (hZ_span z₁ hz₁ z₂).1,
          add_zero, add_zero, add_zero]
        exact Submodule.mem_sup_left (C.mul_mem hc₁ hc₂)
      br_mem' := fun {u v} hu hv ↦ by
        rcases Submodule.mem_sup.mp hu with ⟨c₁, hc₁, z₁, hz₁, rfl⟩
        rcases Submodule.mem_sup.mp hv with ⟨c₂, hc₂, z₂, hz₂, rfl⟩
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
        rw [(hZ_span z₂ hz₂ c₁).2.2.2, (hZ_span z₁ hz₁ c₂).2.2.1, (hZ_span z₁ hz₁ z₂).2.2.1,
          add_zero, add_zero, add_zero]
        exact Submodule.mem_sup_left (C.br_mem hc₁ hc₂) }
  have hCC'_lt : C < C' := by
    refine lt_of_le_of_ne (fun y hy ↦ Submodule.mem_sup_left hy) fun heq ↦ hxC ?_
    have hxC' : x ∈ C' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    rwa [← heq] at hxC'
  have hC'_top : C' = ⊤ := hC_coatom.2 C' hCC'_lt
  have hC'_sub : C.toSubmodule ⊔ (K ∙ x) = ⊤ := by
    have := congr_arg DialgebraSubalgebra.toSubmodule hC'_top
    simpa [C'] using this
  have hder_le_C : lowerCentralSeries M B ⊤ 1 ≤ C.toSubmodule := by
    rw [lowerCentralSeries_one]
    refine sup_le ?_ ?_
    · rw [bilinSpan_le_iff]
      intro u _ v _
      have hu : u ∈ C.toSubmodule ⊔ (K ∙ x) := hC'_sub ▸ trivial
      have hv : v ∈ C.toSubmodule ⊔ (K ∙ x) := hC'_sub ▸ trivial
      rcases Submodule.mem_sup.mp hu with ⟨c₁, hc₁, z₁, hz₁, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨c₂, hc₂, z₂, hz₂, rfl⟩
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
      rw [(hZ_span z₂ hz₂ c₁).2.1, (hZ_span z₁ hz₁ c₂).1, (hZ_span z₁ hz₁ z₂).1,
        add_zero, add_zero, add_zero]
      exact C.mul_mem hc₁ hc₂
    · rw [bilinSpan_le_iff]
      intro u _ v _
      have hu : u ∈ C.toSubmodule ⊔ (K ∙ x) := hC'_sub ▸ trivial
      have hv : v ∈ C.toSubmodule ⊔ (K ∙ x) := hC'_sub ▸ trivial
      rcases Submodule.mem_sup.mp hu with ⟨c₁, hc₁, z₁, hz₁, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨c₂, hc₂, z₂, hz₂, rfl⟩
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
      rw [(hZ_span z₂ hz₂ c₁).2.2.2, (hZ_span z₁ hz₁ c₂).2.2.1, (hZ_span z₁ hz₁ z₂).2.2.1,
        add_zero, add_zero, add_zero]
      exact C.br_mem hc₁ hc₂
  exact hxC (hder_le_C hx_der)

end FrattiniBounds

/-! ### 3. Fitting Decomposition, Lemma 4.6, Theorem 4.7, and Lemma 4.17 -/

section FrattiniIdealNilpotency

/-- Fitting-type decomposition for `P_a`: for any `a ∈ P` and `m : ℕ` in a finite-dimensional
commutative associative algebra `(P, ·)`, `range(P_a^m) ⊔ E_P^A(a) = P`. -/
theorem range_pow_leftMulOp_sup_engelA_eq_top (K : Type*) {P : Type*} [Field K]
    [NonUnitalCommRing P] [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    [FiniteDimensional K P] (a : P) (m : ℕ) :
    LinearMap.range (leftMulOp K a ^ m) ⊔ engelA K a = ⊤ := by
  classical
  set T := leftMulOp K a
  have hrange_anti : Antitone fun k : ℕ ↦ LinearMap.range (T ^ k) :=
    antitone_nat_of_succ_le fun k _ ⟨y, hy⟩ ↦ by
      rw [pow_succ, mul_apply_eq_comp] at hy
      exact ⟨T y, hy⟩
  let f : ℕ → ℕ := fun k ↦ Module.finrank K ↥(LinearMap.range (T ^ k))
  obtain ⟨_, ⟨k₀, rfl⟩, hk₀_min⟩ :=
    WellFounded.has_min Nat.lt_wfRel.wf (Set.range f) ⟨f 0, 0, rfl⟩
  let N := max m k₀
  have h2N_eq_k₀ : LinearMap.range (T ^ (2 * N)) = LinearMap.range (T ^ k₀) :=
    Submodule.eq_of_le_of_finrank_le (hrange_anti (by omega))
      (Nat.le_of_not_lt fun hlt ↦ hk₀_min (f (2 * N)) ⟨2 * N, rfl⟩ hlt)
  have hN_eq_k₀ : LinearMap.range (T ^ N) = LinearMap.range (T ^ k₀) :=
    Submodule.eq_of_le_of_finrank_le (hrange_anti (le_max_right m k₀))
      (Nat.le_of_not_lt fun hlt ↦ hk₀_min (f N) ⟨N, rfl⟩ hlt)
  have hrange_eq : LinearMap.range (T ^ (2 * N)) = LinearMap.range (T ^ N) :=
    h2N_eq_k₀.trans hN_eq_k₀.symm
  rw [eq_top_iff]
  intro x _
  have hx_mem : (T ^ N) x ∈ LinearMap.range (T ^ (2 * N)) :=
    hrange_eq ▸ ⟨x, rfl⟩
  rcases hx_mem with ⟨y, hy⟩
  have h1 : (T ^ N) y ∈ LinearMap.range (T ^ m) :=
    hrange_anti (le_max_left m k₀) ⟨y, rfl⟩
  have h2 : x - (T ^ N) y ∈ engelA K a := by
    rw [mem_engelA]
    refine ⟨N, ?_⟩
    change (T ^ N) (x - (T ^ N) y) = 0
    rw [map_sub, ← mul_apply_eq_comp, ← pow_add, show N + N = 2 * N by omega, hy, sub_self]
  have heq : x = (T ^ N) y + (x - (T ^ N) y) := by abel
  rw [heq]
  exact Submodule.add_mem_sup h1 h2

/-- **Lemma 4.6 (`\label{Frattiniideallem}`, `Jin_Hong_4_27__arxiv.tex:L789-791`)**: let `P` be a
finite-dimensional transposed Poisson algebra, `A` a subideal of `P`, and `I` an ideal of `A` whose
image in `P` lies in `F(P)`. If `A ⧸ I` is associative nilpotent, then `A` is associative nilpotent.
-/
theorem isAssocNilpotent_of_isSubideal_quotient {K P : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalCommRing P] [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    [FiniteDimensional K P] {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    {A : DialgebraSubalgebra (LinearMap.mul K P) B}
    (hA : IsSubideal (LinearMap.mul K P) B A)
    (I : DialgebraIdeal (LinearMap.mul K ↥A) A.restrictBr)
    (hI_frat : A.mapSubtype I.toSubalgebra ≤ frattiniSubalgebra (LinearMap.mul K P) B)
    (hquot : IsAssocNilpotent K (⊤ : Submodule K (QuotientDialgebra I))) :
    IsAssocNilpotent K A.toSubmodule := by
  classical
  rw [isSubideal_def] at hA
  rcases hA with ⟨r, f, hf0, hflast, hfstep⟩
  have hf_zero_le_nat : ∀ (k : ℕ) (hk : k ≤ r), A ≤ f ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact hf0.symm.le
    | succ k ihk =>
      intro hk
      have h1 : A ≤ f (⟨k, by omega⟩ : Fin r).castSucc := ihk (by omega)
      exact h1.trans (hfstep ⟨k, by omega⟩).1
  have hf_zero_le : ∀ j : Fin (r + 1), A ≤ f j := fun j ↦
    hf_zero_le_nat j.val (Nat.le_of_lt_succ j.isLt)
  rcases isAssocNilpotent_iff.mp hquot with ⟨s, hs⟩
  have hI_le : assocLowerCentralSeries K (⊤ : Submodule K ↥A) s ≤ I.toSubmodule := by
    have hmap := map_assocLowerCentralSeries_quotientMk I (⊤ : Submodule K ↥A) s
    have htop : (⊤ : Submodule K ↥A).map (QuotientDialgebra.mkQ I) = ⊤ :=
      (Submodule.map_top (QuotientDialgebra.mkQ I)).trans
        (LinearMap.range_eq_top.mpr (QuotientDialgebra.mkQ_surjective I))
    rw [htop, hs] at hmap
    intro x hx
    rw [← QuotientDialgebra.ker_mkQ I, LinearMap.mem_ker]
    have hx0 : QuotientDialgebra.mkQ I x ∈ (⊥ : Submodule K (QuotientDialgebra I)) :=
      hmap ▸ Submodule.mem_map_of_mem hx
    exact (Submodule.mem_bot K).mp hx0
  have hAs_frat : assocLowerCentralSeries K A.toSubmodule s ≤
      (frattiniSubalgebra (LinearMap.mul K P) B).toSubmodule := by
    rw [← map_assocLowerCentralSeries_subtype A s]
    refine (Submodule.map_mono hI_le).trans ?_
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
    exact hI_frat (DialgebraSubalgebra.mem_mapSubtype.mpr
      ⟨u.2, DialgebraIdeal.mem_toSubalgebra.mpr hu⟩)
  have h_engel_top : ∀ a ∈ A, engelA K a = ⊤ := by
    intro a ha
    have hstep_r : ∀ k : ℕ, (hk : k ≤ r) →
        ∀ y : P, (leftMulOp K a ^ k) y ∈ f ⟨r - k, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk y
        have hidx : (⟨r - 0, by omega⟩ : Fin (r + 1)) = Fin.last r := by
          ext
          simp
        rw [hidx, hflast, pow_zero, one_apply_eq_self]
        exact DialgebraSubalgebra.mem_top y
      | succ k ih =>
        intro hk y
        let j : Fin r := ⟨r - (k + 1), by omega⟩
        have hj_succ : j.succ = ⟨r - k, by omega⟩ := by
          ext
          dsimp [j]
          omega
        have hz : (leftMulOp K a ^ k) y ∈ f j.succ := by
          rw [hj_succ]
          exact ih (by omega) y
        have ha_j : a ∈ f j.castSucc := hf_zero_le j.castSucc ha
        rw [pow_succ', mul_apply_eq_comp, leftMulOp_apply]
        have hidx_cast : j.castSucc = ⟨r - (k + 1), by omega⟩ := by
          ext
          rfl
        rw [← hidx_cast]
        exact ((hfstep j).2 a ha_j _ hz).1
    have hr_in_A : ∀ y : P, (leftMulOp K a ^ r) y ∈ A := by
      intro y
      have := hstep_r r le_rfl y
      have hidx0 : (⟨r - r, by omega⟩ : Fin (r + 1)) = 0 := by
        ext
        simp
      rwa [hidx0, hf0] at this
    have hpow_As : ∀ (t : ℕ) {z : P}, z ∈ A →
        (leftMulOp K a ^ t) z ∈ assocLowerCentralSeries K A.toSubmodule t := by
      intro t
      induction t with
      | zero =>
        intro z hz
        simpa only [pow_zero, one_apply_eq_self, assocLowerCentralSeries_zero] using
          DialgebraSubalgebra.mem_toSubmodule.mpr hz
      | succ t iht =>
        intro z hz
        rw [pow_succ', mul_apply_eq_comp, leftMulOp_apply, assocLowerCentralSeries_succ]
        exact apply_mem_bilinSpan ha (iht hz)
    have hrange_frat : LinearMap.range (leftMulOp K a ^ (s + r)) ≤
        (frattiniSubalgebra (LinearMap.mul K P) B).toSubmodule := by
      rintro _ ⟨y, rfl⟩
      rw [pow_add, mul_apply_eq_comp]
      exact hAs_frat (hpow_As s (hr_in_A y))
    have hfit := range_pow_leftMulOp_sup_engelA_eq_top K a (s + r)
    have hsup_top : (engelAIdeal hB a).toSubalgebra ⊔
        frattiniSubalgebra (LinearMap.mul K P) B = ⊤ := by
      apply DialgebraSubalgebra.toSubmodule_injective
      rw [DialgebraIdeal.toSubmodule_toSubalgebra_sup, toSubmodule_engelAIdeal,
        DialgebraSubalgebra.toSubmodule_top]
      refine top_le_iff.mp ?_
      rw [← hfit, sup_comm]
      exact sup_le le_sup_left (hrange_frat.trans le_sup_right)
    have heq := eq_top_of_sup_frattiniSubalgebra_eq_top hsup_top
    have hsub := congr_arg DialgebraSubalgebra.toSubmodule heq
    rwa [DialgebraIdeal.toSubalgebra_toSubmodule, toSubmodule_engelAIdeal,
      DialgebraSubalgebra.toSubmodule_top] at hsub
  let eA : ↥A ≃ₗ[K] ↥A.toSubmodule :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : FiniteDimensional K ↥A := LinearEquiv.finiteDimensional eA.symm
  have hsub_nil : IsAssocNilpotent K (⊤ : Submodule K ↥A) := by
    rw [isAssocNilpotent_iff_forall_leftMulOp_nilpotent]
    intro a
    let b := Module.finBasis K P
    have hb_mem : ∀ i : Fin (Module.finrank K P), ∃ k : ℕ, (leftMulOp K a.1 ^ k) (b i) = 0 := by
      intro i
      rw [← mem_engelA, h_engel_top a.1 a.2]
      trivial
    choose exp hexp using hb_mem
    let K_max := ∑ i : Fin (Module.finrank K P), exp i
    have hpow_zero : leftMulOp K a.1 ^ K_max = 0 := by
      apply b.ext
      intro i
      have hle_i : exp i ≤ K_max :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hsplit : K_max = (K_max - exp i) + exp i := (Nat.sub_add_cancel hle_i).symm
      rw [hsplit, pow_add, mul_apply_eq_comp, hexp i, map_zero, LinearMap.zero_apply]
    refine ⟨K_max, ?_⟩
    have hcoe : ∀ k : ℕ, ∀ y : ↥A,
        (((leftMulOp K a ^ k) y : ↥A) : P) = (leftMulOp K a.1 ^ k) y.1 := by
      intro k
      induction k with
      | zero =>
        intro _
        rfl
      | succ k ihk =>
        intro y
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, leftMulOp_apply,
          DialgebraSubalgebra.coe_mul, ihk y, leftMulOp_apply]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (((leftMulOp K a ^ K_max) x : ↥A) : P) = 0
    rw [hcoe K_max x, hpow_zero, LinearMap.zero_apply]
  rcases isAssocNilpotent_iff.mp hsub_nil with ⟨m, hm⟩
  refine isAssocNilpotent_iff.mpr ⟨m, ?_⟩
  rw [← map_assocLowerCentralSeries_subtype A m, hm, Submodule.map_bot]

/-- **Theorem 4.7 (`\label{Frattiniidealthm}`, `Jin_Hong_4_27__arxiv.tex:L809-811`)**: in any
finite-dimensional transposed Poisson algebra `(P, ·, B)`, the Frattini ideal `φ(P)` is associative
nilpotent. -/
theorem isAssocNilpotent_frattiniIdeal {K P : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalCommRing P] [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    [FiniteDimensional K P] {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket) :
    IsAssocNilpotent K (frattiniIdeal (LinearMap.mul K P) B).toSubmodule := by
  let Phi := frattiniIdeal (LinearMap.mul K P) B
  let A := Phi.toSubalgebra
  let I : DialgebraIdeal (LinearMap.mul K ↥A) A.restrictBr := ⊤
  have hI_frat : A.mapSubtype I.toSubalgebra ≤ frattiniSubalgebra (LinearMap.mul K P) B :=
    (A.mapSubtype_le I.toSubalgebra).trans (frattiniIdeal_le_frattiniSubalgebra _ _)
  have hquot : IsAssocNilpotent K (⊤ : Submodule K (QuotientDialgebra I)) := by
    refine isAssocNilpotent_iff.mpr ⟨0, ?_⟩
    rw [assocLowerCentralSeries_zero, eq_bot_iff]
    intro q _
    obtain ⟨x, rfl⟩ := QuotientDialgebra.mkQ_surjective I q
    rw [Submodule.mem_bot, QuotientDialgebra.mkQ_eq_zero_iff]
    exact DialgebraIdeal.mem_top x
  have hA_nil := isAssocNilpotent_of_isSubideal_quotient hB Phi.isSubideal I hI_frat hquot
  rwa [DialgebraIdeal.toSubalgebra_toSubmodule] at hA_nil

/-- **Lemma 4.17 (`\label{Frattiniideallem1}`, `Jin_Hong_4_27__arxiv.tex:L930-932`, repaired)**: in
a finite-dimensional dialgebra `(P, M, B)` over a field `K`, if `C` is a subalgebra of `P` and `I`
is an ideal of `P` contained in `F(C)`, then `I` is contained in `F(P)`. -/
theorem le_frattiniSubalgebra_of_ideal_le_subalgebra_frattini {K P : Type*} [Field K]
    [AddCommGroup P] [Module K P] [FiniteDimensional K P] {M B : P →ₗ[K] P →ₗ[K] P}
    {C : DialgebraSubalgebra M B} {I : DialgebraIdeal M B}
    (hIC : I.toSubalgebra ≤ C.mapSubtype (frattiniSubalgebra C.restrictMul C.restrictBr)) :
    I.toSubalgebra ≤ frattiniSubalgebra M B := by
  by_contra hnot
  have hex : ∃ x ∈ I.toSubalgebra, x ∉ frattiniSubalgebra M B := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨x₀, hx₀I, hx₀F⟩ := hex
  rw [mem_frattiniSubalgebra] at hx₀F
  push Not at hx₀F
  obtain ⟨S, hS_coatom, hx₀S⟩ := hx₀F
  have hI_le_C : I.toSubalgebra ≤ C := hIC.trans (C.mapSubtype_le _)
  have hnot_CS : ¬ C ≤ S := fun hCS ↦ hx₀S (hCS (hI_le_C hx₀I))
  have hIS_top : I.toSubalgebra ⊔ S = ⊤ := by
    refine hS_coatom.2 (I.toSubalgebra ⊔ S) ?_
    refine lt_of_le_of_ne le_sup_right fun heq ↦ hx₀S ?_
    rw [heq]
    exact (le_sup_left : I.toSubalgebra ≤ I.toSubalgebra ⊔ S) hx₀I
  have hIS_sub : I.toSubmodule ⊔ S.toSubmodule = ⊤ := by
    have := congr_arg DialgebraSubalgebra.toSubmodule hIS_top
    simpa [DialgebraIdeal.toSubmodule_toSubalgebra_sup] using this
  let eC : ↥C ≃ₗ[K] ↥C.toSubmodule :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : FiniteDimensional K ↥C := LinearEquiv.finiteDimensional eC.symm
  let SC := C.comapSubtype S
  have hSC_lt : SC < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ hnot_CS ?_
    intro c hc
    have hmem : (⟨c, hc⟩ : ↥C) ∈ SC := by
      rw [htop]
      exact DialgebraSubalgebra.mem_top _
    exact DialgebraSubalgebra.mem_comapSubtype.mp hmem
  obtain ⟨MC, hMC_coatom, hSC_MC⟩ := exists_coatom_ge_of_lt_top hSC_lt
  apply hMC_coatom.1
  ext z
  simp only [DialgebraSubalgebra.mem_top, iff_true]
  have hz_mem : z.1 ∈ I.toSubmodule ⊔ S.toSubmodule := hIS_sub ▸ trivial
  rcases Submodule.mem_sup.mp hz_mem with ⟨i, hi, s, hs, his⟩
  have hiC : i ∈ C := hI_le_C (DialgebraIdeal.mem_toSubalgebra.mpr hi)
  have hsC : s ∈ C := by
    have heq : s = z.1 - i := eq_sub_of_add_eq' his
    rw [heq]
    exact C.sub_mem z.2 hiC
  have hi_FC : (⟨i, hiC⟩ : ↥C) ∈ frattiniSubalgebra C.restrictMul C.restrictBr := by
    have hmap := hIC (DialgebraIdeal.mem_toSubalgebra.mpr hi)
    rcases DialgebraSubalgebra.mem_mapSubtype.mp hmap with ⟨_, hmem⟩
    exact hmem
  have hi_MC : (⟨i, hiC⟩ : ↥C) ∈ MC := (mem_frattiniSubalgebra.mp hi_FC) MC hMC_coatom
  have hs_MC : (⟨s, hsC⟩ : ↥C) ∈ MC :=
    hSC_MC (DialgebraSubalgebra.mem_comapSubtype.mpr hs)
  have hz_eq : z = (⟨i, hiC⟩ : ↥C) + ⟨s, hsC⟩ := Subtype.ext his.symm
  rw [hz_eq]
  exact MC.add_mem hi_MC hs_MC

end FrattiniIdealNilpotency

end Papers.arxiv_2604_25586
