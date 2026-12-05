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

public import Papers.arxiv_2604_25586.FrattiniNilpotent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Socles and Zero Socles of Transposed Poisson Algebras

This module formalizes Section 4.3 of Jin and Hong (`arXiv:2604.25586v2`) under standard Lean
axioms: the inclusions `Zsoc(P) ⊆ Nil(P) ⊆ Ann_P(Soc(P))` and their equality when `φ(P) = 0`,
existence of subalgebra complements to abelian ideals disjoint from `φ(P)` in finite dimension,
preservation of Frattini-freeness on complements of minimal abelian ideals and of `Zsoc(P)` in
Lie-nilpotent transposed Poisson algebras, and the Wedderburn-type Levi complement to `Nil_A(P)`
with abelian Lie bracket.

## Main declarations

- `Papers.«arxiv-2604.25586».exists_compl_subalgebra_of_abelian_ideal_inf_frattiniIdeal_eq_bot`:
  Lemma 4.24 (`\label{freelem3}`, repaired under finite-dimensionality).
- `Papers.«arxiv-2604.25586».zeroSocle_le_nilRadical`,
  `Papers.«arxiv-2604.25586».nilRadical_le_annihilator_socle`,
  `Papers.«arxiv-2604.25586».zeroSocle_eq_nilRadical_eq_annihilator_socle`:
  Theorem 4.23 (`\label{freethm2}`).
- `Papers.«arxiv-2604.25586».exists_frattiniFree_compl_of_minimal_abelian_ideal`: Theorem 4.25
  (`\label{freethm3}`).
- `Papers.«arxiv-2604.25586».exists_frattiniFree_compl_zeroSocle`: Corollary 4.26
  (`\label{freecor1}`).
- `Papers.«arxiv-2604.25586».exists_lieAbelian_compl_assocNilRadical`: Corollary 4.27
  (`\label{freecor2}`).

## Source correspondence

From `Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v2`, §4.3):
- Definition 4.22 (L995–998): `socle`, `zeroSocle` (defined in `SeriesDefs.lean`).
- Theorem `\label{freethm2}` (L1003–1005): `zeroSocle_le_nilRadical`,
  `nilRadical_le_annihilator_socle`,
  `zeroSocle_eq_nilRadical_eq_annihilator_socle`.
- Lemma `\label{freelem3}` (L1009–1012):
  `exists_compl_subalgebra_of_abelian_ideal_inf_frattiniIdeal_eq_bot`.
- Theorem `\label{freethm3}` (L1016–1018): `exists_frattiniFree_compl_of_minimal_abelian_ideal`.
- Corollary `\label{freecor1}` (L1048–1050): `exists_frattiniFree_compl_zeroSocle`.
- Corollary `\label{freecor2}` (L1058–1060): `exists_lieAbelian_compl_assocNilRadical`.

## Formalization notes

Lemma `\label{freelem3}` (L1009–1012, quoted from Towers `[31, Lemma 3.6]`) requires
`[FiniteDimensional R Q]`: an infinite-dimensional commutative associative transposed Poisson
counterexample is proved in `Papers/arxiv-2604.25586/CuspCounterexample.lean`
(`counterexample_freelem3`).
-/

@[expose] public section

namespace Papers.arxiv_2604_25586

/-! ### 1. Abelian Zero Socle and Lemma 4.24 (`freelem3`) -/

section DialgebraSocleAndCompl

/-- The zero socle `Zsoc(P)` of any dialgebra `(P, M, B)` is an abelian ideal. -/
theorem isAbelianSubmodule_zeroSocle {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    (M B : Q →ₗ[R] Q →ₗ[R] Q) :
    IsAbelianSubmodule M B (zeroSocle M B).toSubmodule := by
  have hpair : ∀ {A₁ A₂ : DialgebraIdeal M B},
      (IsAtom A₁ ∧ IsAbelianSubmodule M B A₁.toSubmodule) →
      (IsAtom A₂ ∧ IsAbelianSubmodule M B A₂.toSubmodule) →
      ∀ x ∈ A₁.toSubmodule, ∀ y ∈ A₂.toSubmodule, M x y = 0 ∧ B x y = 0 := by
    intro A₁ A₂ h₁ h₂ x hx y hy
    by_cases heq : A₁ = A₂
    · subst heq
      exact isAbelianSubmodule_iff.mp h₁.2 x hx y hy
    · have hinf_bot : A₁ ⊓ A₂ = ⊥ := by
        refine h₁.1.2 (A₁ ⊓ A₂) (lt_of_le_of_ne inf_le_left fun hinf_eq ↦ ?_)
        have hle : A₁ ≤ A₂ := inf_eq_left.mp hinf_eq
        rcases h₂.1.le_iff.mp hle with hbot | hsame
        · exact h₁.1.1 hbot
        · exact heq hsame
      have hsub_bot : A₁.toSubmodule ⊓ A₂.toSubmodule = ⊥ := by
        rw [← DialgebraIdeal.toSubmodule_inf, hinf_bot, DialgebraIdeal.toSubmodule_bot]
      have hm_mem : M x y ∈ A₁.toSubmodule ⊓ A₂.toSubmodule :=
        ⟨A₁.mul_mem_right y hx, A₂.mul_mem_left x hy⟩
      have hb_mem : B x y ∈ A₁.toSubmodule ⊓ A₂.toSubmodule :=
        ⟨A₁.br_mem_right y hx, A₂.br_mem_left x hy⟩
      rw [hsub_bot] at hm_mem hb_mem
      exact ⟨(Submodule.mem_bot R).mp hm_mem, (Submodule.mem_bot R).mp hb_mem⟩
  let U : Submodule R Q :=
    { carrier := {x : Q | ∀ y ∈ (zeroSocle M B).toSubmodule, M x y = 0 ∧ B x y = 0}
      zero_mem' := fun y _ ↦ by
        simp only [map_zero, LinearMap.zero_apply, and_self]
      add_mem' := fun {x₁ x₂} hx₁ hx₂ y hy ↦ by
        simp only [map_add, LinearMap.add_apply, (hx₁ y hy).1, (hx₂ y hy).1,
          (hx₁ y hy).2, (hx₂ y hy).2, add_zero, and_self]
      smul_mem' := fun r {x} hx y hy ↦ by
        simp only [map_smul, LinearMap.smul_apply, (hx y hy).1, (hx y hy).2,
          smul_zero, and_self] }
  have hZ_le_U : (zeroSocle M B).toSubmodule ≤ U := by
    rw [zeroSocle_def, DialgebraIdeal.toSubmodule_sSup]
    refine sSup_le ?_
    rintro _ ⟨A₁, hA₁, rfl⟩ x hx
    let V : Submodule R Q :=
      { carrier := {y : Q | M x y = 0 ∧ B x y = 0}
        zero_mem' := ⟨map_zero _, map_zero _⟩
        add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
          change M x (y₁ + y₂) = 0 ∧ B x (y₁ + y₂) = 0
          rw [map_add, map_add, hy₁.1, hy₂.1, hy₁.2, hy₂.2, add_zero]
          exact ⟨rfl, rfl⟩
        smul_mem' := fun r {y} hy ↦ by
          change M x (r • y) = 0 ∧ B x (r • y) = 0
          rw [map_smul, map_smul, hy.1, hy.2, smul_zero]
          exact ⟨rfl, rfl⟩ }
    have hZ_le_V : (zeroSocle M B).toSubmodule ≤ V := by
      rw [zeroSocle_def, DialgebraIdeal.toSubmodule_sSup]
      refine sSup_le ?_
      rintro _ ⟨A₂, hA₂, rfl⟩ y hy
      exact hpair hA₁ hA₂ x hx y hy
    intro y hy
    exact hZ_le_V hy
  rw [isAbelianSubmodule_iff]
  intro x hx y hy
  exact hZ_le_U hx y hy

/-- **Lemma 4.24 (`\label{freelem3}`, `Jin_Hong_4_27__arxiv.tex:L1009-1012`, repaired)**: if `I` is
an abelian ideal of a finite-dimensional dialgebra `(Q, M, B)` over a field `R` satisfying
`I ⊓ φ(Q) = ⊥`, then there exists a subalgebra `C` of `(Q, M, B)` complementary to `I`
(`Q = I ∔ C`). -/
theorem exists_compl_subalgebra_of_abelian_ideal_inf_frattiniIdeal_eq_bot
    {R Q : Type*} [Field R] [AddCommGroup Q] [Module R Q] [FiniteDimensional R Q]
    {M B : Q →ₗ[R] Q →ₗ[R] Q} {I : DialgebraIdeal M B}
    (hab : IsAbelianSubmodule M B I.toSubmodule) (hinf : I ⊓ frattiniIdeal M B = ⊥) :
    ∃ C : DialgebraSubalgebra M B, IsCompl I.toSubmodule C.toSubmodule := by
  classical
  let S : Finset ℕ := (Finset.Icc 0 (Module.finrank R Q)).filter fun d ↦
    ∃ C : DialgebraSubalgebra M B,
      I.toSubalgebra ⊔ C = ⊤ ∧ Module.finrank R ↥C.toSubmodule = d
  have hS_ne : S.Nonempty := by
    refine ⟨Module.finrank R ↥(⊤ : DialgebraSubalgebra M B).toSubmodule,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Submodule.finrank_le _⟩,
        ⊤, sup_top_eq _, rfl⟩⟩
  rcases (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2 with ⟨C, hIC_top, hC_dim⟩
  have hIC_sub : I.toSubmodule ⊔ C.toSubmodule = ⊤ := by
    have := congr_arg DialgebraSubalgebra.toSubmodule hIC_top
    simpa [DialgebraIdeal.toSubmodule_toSubalgebra_sup] using this
  refine ⟨C, ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr hIC_sub⟩⟩
  let D_sub : Submodule R Q := I.toSubmodule ⊓ C.toSubmodule
  have hab_elem := isAbelianSubmodule_iff.mp hab
  let D : DialgebraIdeal M B :=
    { toSubmodule := D_sub
      mul_mem_left' := fun p {d} hd ↦ by
        have hp : p ∈ I.toSubmodule ⊔ C.toSubmodule := hIC_sub ▸ trivial
        rcases Submodule.mem_sup.mp hp with ⟨a, ha, c, hc, rfl⟩
        rw [map_add, LinearMap.add_apply, (hab_elem a ha d hd.1).1, zero_add]
        exact ⟨I.mul_mem_left c hd.1, C.mul_mem hc hd.2⟩
      mul_mem_right' := fun {d} p hd ↦ by
        have hp : p ∈ I.toSubmodule ⊔ C.toSubmodule := hIC_sub ▸ trivial
        rcases Submodule.mem_sup.mp hp with ⟨a, ha, c, hc, rfl⟩
        rw [map_add, (hab_elem d hd.1 a ha).1, zero_add]
        exact ⟨I.mul_mem_right c hd.1, C.mul_mem hd.2 hc⟩
      br_mem_left' := fun p {d} hd ↦ by
        have hp : p ∈ I.toSubmodule ⊔ C.toSubmodule := hIC_sub ▸ trivial
        rcases Submodule.mem_sup.mp hp with ⟨a, ha, c, hc, rfl⟩
        rw [map_add, LinearMap.add_apply, (hab_elem a ha d hd.1).2, zero_add]
        exact ⟨I.br_mem_left c hd.1, C.br_mem hc hd.2⟩
      br_mem_right' := fun {d} p hd ↦ by
        have hp : p ∈ I.toSubmodule ⊔ C.toSubmodule := hIC_sub ▸ trivial
        rcases Submodule.mem_sup.mp hp with ⟨a, ha, c, hc, rfl⟩
        rw [map_add, (hab_elem d hd.1 a ha).2, zero_add]
        exact ⟨I.br_mem_right c hd.1, C.br_mem hd.2 hc⟩ }
  by_contra hD_ne_bot
  have hD_ideal_ne : D ≠ ⊥ := fun hbot ↦
    hD_ne_bot ((congr_arg DialgebraIdeal.toSubmodule hbot).trans DialgebraIdeal.toSubmodule_bot)
  by_cases hDF : D.toSubalgebra ≤ C.mapSubtype (frattiniSubalgebra C.restrictMul C.restrictBr)
  · have hFP : D.toSubalgebra ≤ frattiniSubalgebra M B :=
      le_frattiniSubalgebra_of_ideal_le_subalgebra_frattini hDF
    have hPhi : D ≤ frattiniIdeal M B := le_frattiniIdeal_of_le_frattiniSubalgebra hFP
    have hDI : D ≤ I := fun _ hx ↦ hx.1
    have hle_bot : D ≤ ⊥ := hinf ▸ le_inf hDI hPhi
    exact hD_ideal_ne (eq_bot_iff.mpr hle_bot)
  · have hex : ∃ d₀ ∈ D.toSubalgebra,
        d₀ ∉ C.mapSubtype (frattiniSubalgebra C.restrictMul C.restrictBr) := by
      by_contra hall
      push Not at hall
      exact hDF hall
    obtain ⟨d₀, hd₀D, hd₀_not⟩ := hex
    have hd₀I : d₀ ∈ I.toSubmodule := hd₀D.1
    have hd₀C : d₀ ∈ C := hd₀D.2
    have hd₀_not_FC : (⟨d₀, hd₀C⟩ : ↥C) ∉ frattiniSubalgebra C.restrictMul C.restrictBr :=
      fun hmem ↦ hd₀_not (DialgebraSubalgebra.mem_mapSubtype.mpr ⟨hd₀C, hmem⟩)
    rw [mem_frattiniSubalgebra] at hd₀_not_FC
    push Not at hd₀_not_FC
    obtain ⟨MC, hMC_coatom, hd₀_not_MC⟩ := hd₀_not_FC
    let DC : DialgebraIdeal C.restrictMul C.restrictBr :=
      { toSubmodule := D_sub.comap C.toSubmodule.subtype
        mul_mem_left' := fun c {x} hx ↦ D.mul_mem_left c.1 hx
        mul_mem_right' := fun {x} c hx ↦ D.mul_mem_right c.1 hx
        br_mem_left' := fun c {x} hx ↦ D.br_mem_left c.1 hx
        br_mem_right' := fun {x} c hx ↦ D.br_mem_right c.1 hx }
    have hd₀_DC : (⟨d₀, hd₀C⟩ : ↥C) ∈ DC.toSubalgebra := ⟨hd₀I, hd₀C⟩
    have hDC_MC_top : DC.toSubalgebra ⊔ MC = ⊤ := by
      refine hMC_coatom.2 (DC.toSubalgebra ⊔ MC) ?_
      refine lt_of_le_of_ne le_sup_right fun heq ↦ hd₀_not_MC ?_
      rw [heq]
      exact (le_sup_left : DC.toSubalgebra ≤ DC.toSubalgebra ⊔ MC) hd₀_DC
    have hDC_MC_sub : DC.toSubmodule ⊔ MC.toSubmodule = ⊤ := by
      have := congr_arg DialgebraSubalgebra.toSubmodule hDC_MC_top
      simpa [DialgebraIdeal.toSubmodule_toSubalgebra_sup] using this
    let C' := C.mapSubtype MC
    have hC_le : C ≤ I.toSubalgebra ⊔ C' := by
      intro c hc
      have hc_sup : (⟨c, hc⟩ : ↥C) ∈ DC.toSubmodule ⊔ MC.toSubmodule := hDC_MC_sub ▸ trivial
      rcases Submodule.mem_sup.mp hc_sup with ⟨u, hu, m, hm, hum⟩
      have huI : u.1 ∈ I.toSubalgebra := hu.1
      have hmC' : m.1 ∈ C' := DialgebraSubalgebra.mem_mapSubtype.mpr ⟨m.2, hm⟩
      have hc_eq : c = u.1 + m.1 := (congr_arg Subtype.val hum).symm
      rw [hc_eq]
      exact (I.toSubalgebra ⊔ C').add_mem
        ((le_sup_left : I.toSubalgebra ≤ I.toSubalgebra ⊔ C') huI)
        ((le_sup_right : C' ≤ I.toSubalgebra ⊔ C') hmC')
    have hIC'_top : I.toSubalgebra ⊔ C' = ⊤ := by
      refine top_le_iff.mp ?_
      rw [← hIC_top]
      exact sup_le le_sup_left hC_le
    have hC'_lt : C' < C := by
      refine lt_of_le_of_ne (C.mapSubtype_le MC) fun heq ↦ hd₀_not_MC ?_
      have hd₀C' : d₀ ∈ C' := heq.symm ▸ hd₀C
      rcases DialgebraSubalgebra.mem_mapSubtype.mp hd₀C' with ⟨_, hmem⟩
      exact hmem
    have hdim_lt : Module.finrank R ↥C'.toSubmodule < S.min' hS_ne := by
      rw [← hC_dim]
      exact Submodule.finrank_lt_finrank_of_lt hC'_lt
    have hC'_mem : Module.finrank R ↥C'.toSubmodule ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Submodule.finrank_le _⟩,
        C', hIC'_top, rfl⟩
    exact Nat.not_lt_of_ge (Finset.min'_le S _ hC'_mem) hdim_lt

/-- **Theorem 4.23 (part 1)** (`\label{freethm2}`, `Jin_Hong_4_27__arxiv.tex:L1003-1005`): in any
dialgebra `(P, M, B)`, `Zsoc(P) ⊆ Nil(P)`. -/
theorem zeroSocle_le_nilRadical {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    (M B : Q →ₗ[R] Q →ₗ[R] Q) :
    zeroSocle M B ≤ nilRadical M B := by
  rw [zeroSocle_def]
  refine sSup_le ?_
  rintro I ⟨_, hab⟩
  refine le_nilRadical_of_isDialgebraNilpotent (isDialgebraNilpotent_iff.mpr ⟨1, ?_⟩)
  rw [lowerCentralSeries_one, hab.1, hab.2, bot_sup_eq]

/-- `Zsoc(P) ≤ Soc(P)` in every dialgebra `(P, M, B)`. -/
theorem zeroSocle_le_socle {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    (M B : Q →ₗ[R] Q →ₗ[R] Q) :
    zeroSocle M B ≤ socle M B := by
  rw [zeroSocle_def]
  exact sSup_le fun _ h ↦ le_socle_of_isAtom h.1

end DialgebraSocleAndCompl

/-! ### 2. Theorem 4.23 (`freethm2`), Theorem 4.25 (`freethm3`), and Corollaries 4.26–4.27 -/

section TransposedPoissonSocles

variable {K P : Type*} [Field K] [NeZero (2 : K)] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

omit [IsScalarTower K P P] [SMulCommClass K P P] in
private lemma inv_two_mem_sub {U : Submodule K P} {x : P} (hx : (2 : ℕ) • x ∈ U) : x ∈ U := by
  have h2 : (2 : K) • x ∈ U := by
    rwa [← Nat.cast_ofNat (n := 2) (R := K), Nat.cast_smul_eq_nsmul]
  have := U.smul_mem (2 : K)⁻¹ h2
  rwa [inv_smul_smul₀ (NeZero.ne 2)] at this

/-- **Theorem 4.23 (part 2)** (`\label{freethm2}`, `Jin_Hong_4_27__arxiv.tex:L1003-1005`): in any
transposed Poisson algebra `(P, ·, B)`, `Nil(P) ⊆ Ann_P(Soc(P))`. -/
theorem nilRadical_le_annihilator_socle {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) :
    (nilRadical (LinearMap.mul K P) B).toSubmodule ≤
      annihilator (LinearMap.mul K P) B (socle (LinearMap.mul K P) B).toSubmodule := by
  rw [nilRadical_def, DialgebraIdeal.toSubmodule_sSup]
  refine sSup_le ?_
  rintro _ ⟨N, hN_nil, rfl⟩
  have hN_atom : ∀ {A : DialgebraIdeal (LinearMap.mul K P) B}, IsAtom A →
      ∀ n ∈ N.toSubmodule, ∀ a ∈ A.toSubmodule,
        n * a = 0 ∧ a * n = 0 ∧ B n a = 0 ∧ B a n = 0 := by
    intro A hA n hn a ha
    by_cases hAN : A ≤ N
    · have hann := (mem_annihilator.mp (minimalIdeal_le_annihilator hB hA hN_nil hAN ha)) n hn
      exact ⟨hann.2.1, hann.1, hann.2.2.2, hann.2.2.1⟩
    · have hinf_bot : A ⊓ N = ⊥ := by
        refine hA.2 (A ⊓ N) (lt_of_le_of_ne inf_le_left fun heq ↦ ?_)
        exact hAN (inf_eq_left.mp heq)
      have hsub_bot : A.toSubmodule ⊓ N.toSubmodule = ⊥ := by
        rw [← DialgebraIdeal.toSubmodule_inf, hinf_bot, DialgebraIdeal.toSubmodule_bot]
      have h1 : n * a ∈ A.toSubmodule ⊓ N.toSubmodule :=
        ⟨A.mul_mem_left n ha, N.mul_mem_right a hn⟩
      have h2 : a * n ∈ A.toSubmodule ⊓ N.toSubmodule :=
        ⟨A.mul_mem_right n ha, N.mul_mem_left a hn⟩
      have h3 : B n a ∈ A.toSubmodule ⊓ N.toSubmodule :=
        ⟨A.br_mem_left n ha, N.br_mem_right a hn⟩
      have h4 : B a n ∈ A.toSubmodule ⊓ N.toSubmodule :=
        ⟨A.br_mem_right n ha, N.br_mem_left a hn⟩
      rw [hsub_bot] at h1 h2 h3 h4
      exact ⟨(Submodule.mem_bot K).mp h1, (Submodule.mem_bot K).mp h2,
        (Submodule.mem_bot K).mp h3, (Submodule.mem_bot K).mp h4⟩
  intro n hn
  rw [mem_annihilator]
  let V : Submodule K P :=
    { carrier := {y : P | n * y = 0 ∧ y * n = 0 ∧ B n y = 0 ∧ B y n = 0}
      zero_mem' := ⟨mul_zero n, zero_mul n, map_zero _, by rw [map_zero, LinearMap.zero_apply]⟩
      add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
        change n * (y₁ + y₂) = 0 ∧ (y₁ + y₂) * n = 0 ∧
          B n (y₁ + y₂) = 0 ∧ B (y₁ + y₂) n = 0
        simp only [mul_add, add_mul, map_add, LinearMap.add_apply,
          hy₁.1, hy₂.1, hy₁.2.1, hy₂.2.1, hy₁.2.2.1, hy₂.2.2.1, hy₁.2.2.2, hy₂.2.2.2,
          add_zero, and_self]
      smul_mem' := fun c {y} hy ↦ by
        change n * (c • y) = 0 ∧ (c • y) * n = 0 ∧
          B n (c • y) = 0 ∧ B (c • y) n = 0
        simp only [mul_smul_comm, smul_mul_assoc, map_smul,
          LinearMap.smul_apply, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, smul_zero, and_self] }
  have hS_le_V : (socle (LinearMap.mul K P) B).toSubmodule ≤ V := by
    rw [socle_def, DialgebraIdeal.toSubmodule_sSup]
    refine sSup_le ?_
    rintro _ ⟨A, hA, rfl⟩ a ha
    exact hN_atom hA n hn a ha
  intro y hy
  exact hS_le_V hy

/-- **Theorem 4.23 (part 3)** (`\label{freethm2}`, `Jin_Hong_4_27__arxiv.tex:L1003-1005`): in a
finite-dimensional transposed Poisson algebra `(P, ·, B)` with `φ(P) = 0`,
`Zsoc(P) = Nil(P) = Ann_P(Soc(P))`. -/
theorem zeroSocle_eq_nilRadical_eq_annihilator_socle
    [FiniteDimensional K P] {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hphi : frattiniIdeal (LinearMap.mul K P) B = ⊥) :
    (zeroSocle (LinearMap.mul K P) B).toSubmodule =
        (nilRadical (LinearMap.mul K P) B).toSubmodule ∧
      (nilRadical (LinearMap.mul K P) B).toSubmodule =
        annihilator (LinearMap.mul K P) B (socle (LinearMap.mul K P) B).toSubmodule := by
  let Z := zeroSocle (LinearMap.mul K P) B
  let N := nilRadical (LinearMap.mul K P) B
  let S := socle (LinearMap.mul K P) B
  let W := annihilatorIdeal hB S
  have hZN : Z.toSubmodule ≤ N.toSubmodule :=
    DialgebraIdeal.le_iff_toSubmodule_le.mp (zeroSocle_le_nilRadical (LinearMap.mul K P) B)
  have hNW : N.toSubmodule ≤ W.toSubmodule := nilRadical_le_annihilator_socle hB
  have hZS : Z.toSubmodule ≤ S.toSubmodule :=
    DialgebraIdeal.le_iff_toSubmodule_le.mp (zeroSocle_le_socle (LinearMap.mul K P) B)
  have hZ_ab : IsAbelianSubmodule (LinearMap.mul K P) B Z.toSubmodule :=
    isAbelianSubmodule_zeroSocle (LinearMap.mul K P) B
  have hZ_inf : Z ⊓ frattiniIdeal (LinearMap.mul K P) B = ⊥ := by
    rw [hphi, inf_bot_eq]
  obtain ⟨C, hcompl⟩ :=
    exists_compl_subalgebra_of_abelian_ideal_inf_frattiniIdeal_eq_bot hZ_ab hZ_inf
  let K0_sub : Submodule K P := W.toSubmodule ⊓ C.toSubmodule
  let K0 : DialgebraIdeal (LinearMap.mul K P) B :=
    mkTPIdeal hB K0_sub
      (fun p k hk ↦ by
        have hp : p ∈ Z.toSubmodule ⊔ C.toSubmodule := hcompl.sup_eq_top ▸ trivial
        rcases Submodule.mem_sup.mp hp with ⟨z, hz, c, hc, rfl⟩
        have hkz := (mem_annihilator.mp hk.1) z (hZS hz)
        change (z + c) * k ∈ K0_sub
        rw [add_mul, show z * k = 0 from hkz.2.1, zero_add]
        exact ⟨W.mul_mem_left c hk.1, C.mul_mem hc hk.2⟩)
      (fun p k hk ↦ by
        have hp : p ∈ Z.toSubmodule ⊔ C.toSubmodule := hcompl.sup_eq_top ▸ trivial
        rcases Submodule.mem_sup.mp hp with ⟨z, hz, c, hc, rfl⟩
        have hkz := (mem_annihilator.mp hk.1) z (hZS hz)
        rw [map_add, LinearMap.add_apply, hkz.2.2.2, zero_add]
        exact ⟨W.br_mem_left c hk.1, C.br_mem hc hk.2⟩)
  have hK0_bot : K0 = ⊥ := by
    by_contra hK0_ne
    obtain ⟨M, hM_atom, hMK0⟩ := exists_atom_le_of_ne_bot hK0_ne
    have hMS : M ≤ S := le_socle_of_isAtom hM_atom
    have hM_ab : IsAbelianSubmodule (LinearMap.mul K P) B M.toSubmodule := by
      rw [isAbelianSubmodule_iff]
      intro x hx y hy
      have hxW : x ∈ W.toSubmodule := (DialgebraIdeal.le_iff_toSubmodule_le.mp hMK0 hx).1
      have hyS : y ∈ S.toSubmodule := DialgebraIdeal.le_iff_toSubmodule_le.mp hMS hy
      have hxy := (mem_annihilator.mp hxW) y hyS
      exact ⟨hxy.1, hxy.2.2.1⟩
    have hMZ : M ≤ Z := le_zeroSocle_of_isAtom_abelian hM_atom hM_ab
    have hMC : M.toSubmodule ≤ C.toSubmodule := fun _ hx ↦
      (DialgebraIdeal.le_iff_toSubmodule_le.mp hMK0 hx).2
    have hM_bot_sub : M.toSubmodule ≤ ⊥ :=
      hcompl.inf_eq_bot ▸ le_inf (DialgebraIdeal.le_iff_toSubmodule_le.mp hMZ) hMC
    exact hM_atom.1 (DialgebraIdeal.toSubmodule_injective
      ((eq_bot_iff.mpr hM_bot_sub).trans DialgebraIdeal.toSubmodule_bot.symm))
  have hWZ : W.toSubmodule ≤ Z.toSubmodule := by
    intro w hw
    have hw_sup : w ∈ Z.toSubmodule ⊔ C.toSubmodule := hcompl.sup_eq_top ▸ trivial
    rcases Submodule.mem_sup.mp hw_sup with ⟨z, hz, c, hc, rfl⟩
    have hcW : c ∈ W.toSubmodule := by
      have heq : c = (z + c) - z := by abel
      rw [heq]
      exact W.sub_mem hw (hZN.trans hNW hz)
    have hc_mem : c ∈ K0.toSubmodule := ⟨hcW, hc⟩
    rw [hK0_bot, DialgebraIdeal.toSubmodule_bot] at hc_mem
    rw [(Submodule.mem_bot K).mp hc_mem, add_zero]
    exact hz
  exact ⟨le_antisymm hZN (hNW.trans hWZ), le_antisymm hNW (hWZ.trans hZN)⟩

/-- Monotonicity of `assocLowerCentralSeries` in the submodule argument. -/
theorem assocLowerCentralSeries_mono_sub {R Q : Type*} [CommRing R] [NonUnitalCommRing Q]
    [Module R Q] [IsScalarTower R Q Q] [SMulCommClass R Q Q] {U V : Submodule R Q} (h : U ≤ V) :
    ∀ k : ℕ, assocLowerCentralSeries R U k ≤ assocLowerCentralSeries R V k
  | 0 => by simpa only [assocLowerCentralSeries_zero] using h
  | k + 1 => by
      rw [assocLowerCentralSeries_succ, assocLowerCentralSeries_succ]
      exact bilinSpan_mono h (assocLowerCentralSeries_mono_sub h k)

/-- **Theorem 4.25 (`\label{freethm3}`, `Jin_Hong_4_27__arxiv.tex:L1016-1018`)**: let `(P, ·, B)`
be a finite-dimensional Lie-nilpotent transposed Poisson algebra with `φ(P) = 0`, and let `M` be a
minimal abelian ideal of `P`. Then there exists a subalgebra `B₁` of `P` such that `P = M ∔ B₁` and
`φ(B₁) = ⊥`. -/
theorem exists_frattiniFree_compl_of_minimal_abelian_ideal [FiniteDimensional K P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hLie : IsLieNilpotent B (⊤ : Submodule K P))
    (hphi : frattiniIdeal (LinearMap.mul K P) B = ⊥)
    {M : DialgebraIdeal (LinearMap.mul K P) B}
    (hM_atom : IsAtom M) (hM_ab : IsAbelianSubmodule (LinearMap.mul K P) B M.toSubmodule) :
    ∃ B₁ : DialgebraSubalgebra (LinearMap.mul K P) B,
      IsCompl M.toSubmodule B₁.toSubmodule ∧
        frattiniIdeal B₁.restrictMul B₁.restrictBr = ⊥ := by
  have hM_inf : M ⊓ frattiniIdeal (LinearMap.mul K P) B = ⊥ := by
    rw [hphi, inf_bot_eq]
  obtain ⟨B₁, hcompl⟩ :=
    exists_compl_subalgebra_of_abelian_ideal_inf_frattiniIdeal_eq_bot hM_ab hM_inf
  refine ⟨B₁, hcompl, ?_⟩
  let eB₁ : ↥B₁ ≃ₗ[K] ↥B₁.toSubmodule :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : FiniteDimensional K ↥B₁ := LinearEquiv.finiteDimensional eB₁.symm
  have hB₁_tp : B₁.restrictBr.IsTransposedPoissonBracket :=
    B₁.isTransposedPoissonBracket_restrictBr hB
  let PhiB := frattiniIdeal B₁.restrictMul B₁.restrictBr
  let Phi := B₁.mapSubtype PhiB.toSubalgebra
  have hPhi_assoc : IsAssocNilpotent K Phi.toSubmodule := by
    have hPhiB_assoc : IsAssocNilpotent K
        (frattiniIdeal (LinearMap.mul K ↥B₁) B₁.restrictBr).toSubmodule :=
      isAssocNilpotent_frattiniIdeal hB₁_tp
    rw [B₁.linearMap_mul_eq_restrictMul] at hPhiB_assoc
    rcases isAssocNilpotent_iff.mp hPhiB_assoc with ⟨r, hr⟩
    have hPhiP_assoc : IsAssocNilpotent K (⊤ : Submodule K ↥Phi) := by
      refine isAssocNilpotent_iff.mpr ⟨r, eq_bot_iff.mpr ?_⟩
      let f_incl : ↥Phi →ₗ[K] ↥B₁ :=
        { toFun := fun x ↦ ⟨x.1, B₁.mapSubtype_le _ x.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hmap0 : (⊤ : Submodule K ↥Phi).map f_incl = PhiB.toSubmodule := by
        ext y
        simp only [f_incl, Submodule.mem_map, Submodule.mem_top, true_and,
          LinearMap.coe_mk, AddHom.coe_mk]
        constructor
        · rintro ⟨x, rfl⟩
          rcases DialgebraSubalgebra.mem_mapSubtype.mp x.2 with ⟨_, hy⟩
          exact DialgebraIdeal.mem_toSubalgebra.mp hy
        · intro hy
          refine ⟨⟨y.1, DialgebraSubalgebra.mem_mapSubtype.mpr
            ⟨y.2, DialgebraIdeal.mem_toSubalgebra.mpr hy⟩⟩, ?_⟩
          ext
          rfl
      have hmap : ∀ k : ℕ,
          (assocLowerCentralSeries K (⊤ : Submodule K ↥Phi) k).map f_incl =
            assocLowerCentralSeries K PhiB.toSubmodule k := by
        intro k
        induction k with
        | zero =>
          simpa only [assocLowerCentralSeries_zero] using hmap0
        | succ k ihk =>
          rw [assocLowerCentralSeries_succ, assocLowerCentralSeries_succ,
            map_bilinSpan_of_intertwine f_incl (LinearMap.mul K ↥Phi) (LinearMap.mul K ↥B₁)
              (fun _ _ ↦ rfl),
            ihk, hmap0]
      intro x hx
      have hx_img : (⟨x.1, B₁.mapSubtype_le _ x.2⟩ : ↥B₁) ∈ (⊥ : Submodule K ↥B₁) := by
        rw [← hr, ← hmap r]
        exact Submodule.mem_map_of_mem hx
      rw [Submodule.mem_bot] at hx_img ⊢
      exact Subtype.ext (congr_arg (Subtype.val : ↥B₁ → P) hx_img)
    rcases isAssocNilpotent_iff.mp hPhiP_assoc with ⟨r, hr⟩
    refine isAssocNilpotent_iff.mpr ⟨r, ?_⟩
    rw [← map_assocLowerCentralSeries_subtype Phi r, hr, Submodule.map_bot]
  rcases isAssocNilpotent_iff.mp hPhi_assoc with ⟨r, hr_Phi⟩
  let Ksub : DialgebraSubalgebra (LinearMap.mul K P) B := M.toSubalgebra ⊔ Phi
  have hKsub_mod : Ksub.toSubmodule = M.toSubmodule ⊔ Phi.toSubmodule :=
    DialgebraIdeal.toSubmodule_toSubalgebra_sup M Phi
  have hM_elem := isAbelianSubmodule_iff.mp hM_ab
  have hK_assoc : IsAssocNilpotent K Ksub.toSubmodule := by
    have hstep1 : ∀ k : ℕ, assocLowerCentralSeries K Ksub.toSubmodule k ≤
        M.toSubmodule ⊔ assocLowerCentralSeries K Phi.toSubmodule k := by
      intro k
      induction k with
      | zero =>
        simp only [assocLowerCentralSeries_zero, hKsub_mod, le_rfl]
      | succ k ihk =>
        rw [assocLowerCentralSeries_succ]
        refine (bilinSpan_mono le_rfl ihk).trans ?_
        rw [bilinSpan_le_iff]
        intro x hx y hy
        rw [hKsub_mod] at hx
        rcases Submodule.mem_sup.mp hx with ⟨m₁, hm₁, u₁, hu₁, rfl⟩
        rcases Submodule.mem_sup.mp hy with ⟨m₂, hm₂, u₂, hu₂, rfl⟩
        change (m₁ + u₁) * (m₂ + u₂) ∈ _
        rw [add_mul, mul_add, mul_add]
        have h1 : m₁ * m₂ ∈ M.toSubmodule := M.mul_mem_left m₁ hm₂
        have h2 : u₁ * m₂ ∈ M.toSubmodule := M.mul_mem_left u₁ hm₂
        have h3 : m₁ * u₂ ∈ M.toSubmodule := M.mul_mem_right u₂ hm₁
        have h4 : u₁ * u₂ ∈ assocLowerCentralSeries K Phi.toSubmodule (k + 1) := by
          rw [assocLowerCentralSeries_succ]
          exact apply_mem_bilinSpan hu₁ hu₂
        have hrearr : m₁ * m₂ + m₁ * u₂ + (u₁ * m₂ + u₁ * u₂) =
            (m₁ * m₂ + u₁ * m₂ + m₁ * u₂) + u₁ * u₂ := by abel
        rw [hrearr]
        exact Submodule.add_mem_sup (M.add_mem (M.add_mem h1 h2) h3) h4
    have hr_le_M : assocLowerCentralSeries K Ksub.toSubmodule r ≤ M.toSubmodule := by
      have := hstep1 r
      rwa [hr_Phi, sup_bot_eq] at this
    have hstep2 : ∀ j : ℕ, assocLowerCentralSeries K Ksub.toSubmodule (r + 1 + j) ≤
        bilinSpan (LinearMap.mul K P) (assocLowerCentralSeries K Phi.toSubmodule j)
          M.toSubmodule := by
      intro j
      induction j with
      | zero =>
        rw [Nat.add_zero, assocLowerCentralSeries_succ, assocLowerCentralSeries_zero]
        refine (bilinSpan_mono le_rfl hr_le_M).trans ?_
        rw [bilinSpan_le_iff]
        intro x hx m hm
        rw [hKsub_mod] at hx
        rcases Submodule.mem_sup.mp hx with ⟨m₀, hm₀, u, hu, rfl⟩
        change (m₀ + u) * m ∈ _
        rw [add_mul, show m₀ * m = 0 from (hM_elem m₀ hm₀ m hm).1, zero_add]
        exact apply_mem_bilinSpan hu hm
      | succ j ihj =>
        rw [show r + 1 + (j + 1) = (r + 1 + j) + 1 by omega, assocLowerCentralSeries_succ]
        refine (bilinSpan_mono le_rfl ihj).trans ?_
        rw [bilinSpan_le_iff]
        intro x hx y hy
        rw [hKsub_mod] at hx
        rcases Submodule.mem_sup.mp hx with ⟨m₀, hm₀, u, hu, rfl⟩
        refine bilinSpan_induction (motive := fun z ↦ (m₀ + u) * z ∈
          bilinSpan (LinearMap.mul K P) (assocLowerCentralSeries K Phi.toSubmodule (j + 1))
            M.toSubmodule)
          hy ?_ (by
            rw [mul_zero]
            exact Submodule.zero_mem _)
          (fun a b ha hb ↦ mul_add (m₀ + u) a b ▸ Submodule.add_mem _ ha hb)
          (fun c a ha ↦ mul_smul_comm c (m₀ + u) a ▸ Submodule.smul_mem _ c ha)
        intro w hw m hm
        change (m₀ + u) * (w * m) ∈ _
        have hwm_M : w * m ∈ M.toSubmodule := M.mul_mem_left w hm
        rw [add_mul, show m₀ * (w * m) = 0 from (hM_elem m₀ hm₀ (w * m) hwm_M).1, zero_add,
          ← mul_assoc]
        have huw : u * w ∈ assocLowerCentralSeries K Phi.toSubmodule (j + 1) := by
          rw [assocLowerCentralSeries_succ]
          exact apply_mem_bilinSpan hu hw
        exact apply_mem_bilinSpan huw hm
    refine isAssocNilpotent_iff.mpr ⟨r + 1 + r, eq_bot_iff.mpr ?_⟩
    have hfin := hstep2 r
    rw [hr_Phi] at hfin
    refine hfin.trans (eq_bot_iff.mp ?_)
    rw [bilinSpan_eq_bot_iff]
    intro x hx _ _
    rw [(Submodule.mem_bot K).mp hx, map_zero, LinearMap.zero_apply]
  have hK_lie : IsLieNilpotent B Ksub.toSubmodule := by
    rcases isLieNilpotent_iff.mp hLie with ⟨s, hs⟩
    exact isLieNilpotent_iff.mpr ⟨s, eq_bot_iff.mpr
      ((lieLowerCentralSeries_mono B (le_top : Ksub.toSubmodule ≤ ⊤) s).trans hs.le)⟩
  have hK_nil : IsDialgebraNilpotent (LinearMap.mul K P) B Ksub.toSubmodule :=
    (isDialgebraNilpotent_subalgebra_iff_assoc_and_lie hB Ksub).mpr ⟨hK_assoc, hK_lie⟩
  have hPhi_mul_B₁ : ∀ b ∈ B₁, ∀ u ∈ Phi, b * u ∈ Phi ∧ B b u ∈ Phi := by
    intro b hb u hu
    rcases DialgebraSubalgebra.mem_mapSubtype.mp hu with ⟨huB₁, huPhi⟩
    have hu_id : (⟨u, huB₁⟩ : ↥B₁) ∈ PhiB := DialgebraIdeal.mem_toSubalgebra.mp huPhi
    have hmul := PhiB.mul_mem_left ⟨b, hb⟩ hu_id
    have hbr := PhiB.br_mem_left ⟨b, hb⟩ hu_id
    exact ⟨DialgebraSubalgebra.mem_mapSubtype.mpr
        ⟨B₁.mul_mem hb huB₁, DialgebraIdeal.mem_toSubalgebra.mpr hmul⟩,
      DialgebraSubalgebra.mem_mapSubtype.mpr
        ⟨B₁.br_mem hb huB₁, DialgebraIdeal.mem_toSubalgebra.mpr hbr⟩⟩
  let K1_sub : Submodule K P :=
    bilinSpan (LinearMap.mul K P) M.toSubmodule Phi.toSubmodule ⊔
      bilinSpan B M.toSubmodule Phi.toSubmodule
  let K1 : DialgebraIdeal (LinearMap.mul K P) B :=
    mkTPIdeal hB K1_sub
      (fun p x hx ↦ by
        rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        rw [mul_add]
        refine K1_sub.add_mem ?_ ?_
        · refine bilinSpan_induction (motive := fun y ↦ p * y ∈ K1_sub) hx₁ ?_ (by
              rw [mul_zero]
              exact K1_sub.zero_mem)
            (fun a b ha hb ↦ mul_add p a b ▸ K1_sub.add_mem ha hb)
            (fun c a ha ↦ mul_smul_comm c p a ▸ K1_sub.smul_mem c ha)
          intro m hm u hu
          change p * (m * u) ∈ K1_sub
          rw [← mul_assoc]
          exact Submodule.mem_sup_left (apply_mem_bilinSpan (M.mul_mem_left p hm) hu)
        · refine bilinSpan_induction (motive := fun y ↦ p * y ∈ K1_sub) hx₂ ?_ (by
              rw [mul_zero]
              exact K1_sub.zero_mem)
            (fun a b ha hb ↦ mul_add p a b ▸ K1_sub.add_mem ha hb)
            (fun c a ha ↦ mul_smul_comm c p a ▸ K1_sub.smul_mem c ha)
          intro m hm u hu
          refine inv_two_mem_sub ?_
          rw [hB.transposedLeibniz m u p]
          have h1 : B (p * m) u ∈ K1_sub :=
            Submodule.mem_sup_right (apply_mem_bilinSpan (M.mul_mem_left p hm) hu)
          have hp_sup : p ∈ M.toSubmodule ⊔ B₁.toSubmodule := hcompl.sup_eq_top ▸ trivial
          rcases Submodule.mem_sup.mp hp_sup with ⟨m₀, hm₀, b₀, hb₀, rfl⟩
          have h2 : B m ((m₀ + b₀) * u) ∈ K1_sub := by
            rw [add_mul, map_add, (hM_elem m hm (m₀ * u) (M.mul_mem_right u hm₀)).2, zero_add]
            exact Submodule.mem_sup_right (apply_mem_bilinSpan hm (hPhi_mul_B₁ b₀ hb₀ u hu).1)
          exact K1_sub.add_mem h1 h2)
      (fun p x hx ↦ by
        rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        rw [map_add]
        refine K1_sub.add_mem ?_ ?_
        · refine bilinSpan_induction (motive := fun y ↦ B p y ∈ K1_sub) hx₁ ?_ (by
              rw [map_zero]
              exact K1_sub.zero_mem)
            (fun a b ha hb ↦ (map_add (B p) a b).symm ▸ K1_sub.add_mem ha hb)
            (fun c a ha ↦ (map_smul (B p) c a).symm ▸ K1_sub.smul_mem c ha)
          intro m hm u hu
          change B p (m * u) ∈ K1_sub
          rw [hB.skew p (m * u), mul_comm m u]
          refine K1_sub.neg_mem ?_
          have htl := hB.transposedLeibniz m p u
          have heq : B (u * m) p = (2 : ℕ) • (u * B m p) - B m (u * p) :=
            eq_sub_of_add_eq htl.symm
          rw [heq]
          have h1 : u * B m p ∈ K1_sub := by
            rw [mul_comm]
            exact Submodule.mem_sup_left (apply_mem_bilinSpan (M.br_mem_right p hm) hu)
          have hp_sup : p ∈ M.toSubmodule ⊔ B₁.toSubmodule := hcompl.sup_eq_top ▸ trivial
          rcases Submodule.mem_sup.mp hp_sup with ⟨m₀, hm₀, b₀, hb₀, rfl⟩
          have h2 : B m (u * (m₀ + b₀)) ∈ K1_sub := by
            rw [mul_add, map_add, (hM_elem m hm (u * m₀) (M.mul_mem_left u hm₀)).2, zero_add,
              mul_comm u b₀]
            exact Submodule.mem_sup_right (apply_mem_bilinSpan hm (hPhi_mul_B₁ b₀ hb₀ u hu).1)
          exact K1_sub.sub_mem (K1_sub.nsmul_mem h1 2) h2
        · refine bilinSpan_induction (motive := fun y ↦ B p y ∈ K1_sub) hx₂ ?_ (by
              rw [map_zero]
              exact K1_sub.zero_mem)
            (fun a b ha hb ↦ (map_add (B p) a b).symm ▸ K1_sub.add_mem ha hb)
            (fun c a ha ↦ (map_smul (B p) c a).symm ▸ K1_sub.smul_mem c ha)
          intro m hm u hu
          have hjac : B p (B m u) = B (B p m) u + B m (B p u) := by
            have h1 := hB.jacobi p m u
            rw [hB.skew u p, map_neg, hB.skew u (B p m)] at h1
            exact eq_of_sub_eq_zero (by
              calc B p (B m u) - (B (B p m) u + B m (B p u))
                  = B p (B m u) + -B m (B p u) + -B (B p m) u := by abel
                _ = 0 := h1)
          rw [hjac]
          have h1 : B (B p m) u ∈ K1_sub :=
            Submodule.mem_sup_right (apply_mem_bilinSpan (M.br_mem_left p hm) hu)
          have hp_sup : p ∈ M.toSubmodule ⊔ B₁.toSubmodule := hcompl.sup_eq_top ▸ trivial
          rcases Submodule.mem_sup.mp hp_sup with ⟨m₀, hm₀, b₀, hb₀, rfl⟩
          have h2 : B m (B (m₀ + b₀) u) ∈ K1_sub := by
            rw [map_add, LinearMap.add_apply, map_add,
              (hM_elem m hm (B m₀ u) (M.br_mem_right u hm₀)).2, zero_add]
            exact Submodule.mem_sup_right (apply_mem_bilinSpan hm (hPhi_mul_B₁ b₀ hb₀ u hu).2)
          exact K1_sub.add_mem h1 h2)
  have hK1_le_M : K1 ≤ M := by
    rw [DialgebraIdeal.le_iff_toSubmodule_le]
    refine sup_le ?_ ?_
    · rw [bilinSpan_le_iff]
      intro m hm u _
      exact M.mul_mem_right u hm
    · rw [bilinSpan_le_iff]
      intro m hm u _
      exact M.br_mem_right u hm
  have hK1_bot : K1 = ⊥ := by
    rcases hM_atom.le_iff.mp hK1_le_M with hbot | hK1M
    · exact hbot
    · exfalso
      have hind : ∀ i : ℕ, M.toSubmodule ≤
          lowerCentralSeries (LinearMap.mul K P) B Ksub.toSubmodule i := by
        intro i
        induction i with
        | zero =>
          rw [lowerCentralSeries_zero, hKsub_mod]
          exact le_sup_left
        | succ i ihi =>
          rw [← congr_arg DialgebraIdeal.toSubmodule hK1M, lowerCentralSeries_succ]
          refine le_iSup_of_le ⟨i, Nat.lt_succ_self i⟩ ?_
          simp only [Nat.sub_self, lowerCentralSeries_zero]
          have hPhi_le_K : Phi.toSubmodule ≤ Ksub.toSubmodule := by
            rw [hKsub_mod]
            exact le_sup_right
          exact sup_le_sup (bilinSpan_mono ihi hPhi_le_K) (bilinSpan_mono ihi hPhi_le_K)
      rcases isDialgebraNilpotent_iff.mp hK_nil with ⟨s, hs⟩
      have hM_bot : M = ⊥ := by
        apply DialgebraIdeal.toSubmodule_injective
        rw [DialgebraIdeal.toSubmodule_bot]
        exact eq_bot_iff.mpr ((hind s).trans hs.le)
      exact hM_atom.1 hM_bot
  have hM_Phi_zero : ∀ m ∈ M.toSubmodule, ∀ u ∈ Phi, m * u = 0 ∧ B m u = 0 := by
    intro m hm u hu
    have h1 : m * u ∈ K1.toSubmodule := Submodule.mem_sup_left (apply_mem_bilinSpan hm hu)
    have h2 : B m u ∈ K1.toSubmodule := Submodule.mem_sup_right (apply_mem_bilinSpan hm hu)
    rw [hK1_bot, DialgebraIdeal.toSubmodule_bot] at h1 h2
    exact ⟨(Submodule.mem_bot K).mp h1, (Submodule.mem_bot K).mp h2⟩
  let Phi_id : DialgebraIdeal (LinearMap.mul K P) B :=
    mkTPIdeal hB Phi.toSubmodule
      (fun p u hu ↦ by
        have hp_sup : p ∈ M.toSubmodule ⊔ B₁.toSubmodule := hcompl.sup_eq_top ▸ trivial
        rcases Submodule.mem_sup.mp hp_sup with ⟨m, hm, b, hb, rfl⟩
        change (m + b) * u ∈ Phi.toSubmodule
        rw [add_mul, (hM_Phi_zero m hm u hu).1, zero_add]
        exact (hPhi_mul_B₁ b hb u hu).1)
      (fun p u hu ↦ by
        have hp_sup : p ∈ M.toSubmodule ⊔ B₁.toSubmodule := hcompl.sup_eq_top ▸ trivial
        rcases Submodule.mem_sup.mp hp_sup with ⟨m, hm, b, hb, rfl⟩
        rw [map_add, LinearMap.add_apply, (hM_Phi_zero m hm u hu).2, zero_add]
        exact (hPhi_mul_B₁ b hb u hu).2)
  have hPhi_id_le_FB : Phi_id.toSubalgebra ≤
      B₁.mapSubtype (frattiniSubalgebra B₁.restrictMul B₁.restrictBr) := by
    have hsub : Phi ≤ B₁.mapSubtype (frattiniSubalgebra B₁.restrictMul B₁.restrictBr) := by
      intro x hx
      rcases DialgebraSubalgebra.mem_mapSubtype.mp hx with ⟨hxB₁, hxPhiB⟩
      exact DialgebraSubalgebra.mem_mapSubtype.mpr
        ⟨hxB₁, frattiniIdeal_le_frattiniSubalgebra _ _ hxPhiB⟩
    exact hsub
  have hPhi_id_FP : Phi_id.toSubalgebra ≤ frattiniSubalgebra (LinearMap.mul K P) B :=
    le_frattiniSubalgebra_of_ideal_le_subalgebra_frattini hPhi_id_le_FB
  have hPhi_id_bot : Phi_id = ⊥ :=
    eq_bot_iff.mpr (hphi ▸ le_frattiniIdeal_of_le_frattiniSubalgebra hPhi_id_FP)
  apply DialgebraIdeal.toSubmodule_injective
  rw [DialgebraIdeal.toSubmodule_bot, eq_bot_iff]
  intro y hy
  have hy_mem : y.1 ∈ Phi_id.toSubmodule :=
    DialgebraSubalgebra.mem_mapSubtype.mpr ⟨y.2, DialgebraIdeal.mem_toSubalgebra.mpr hy⟩
  rw [hPhi_id_bot, DialgebraIdeal.toSubmodule_bot] at hy_mem
  rw [Submodule.mem_bot] at hy_mem ⊢
  exact Subtype.ext hy_mem

end TransposedPoissonSocles

section ZeroSocleCompl

private lemma exists_frattiniFree_compl_zeroSocle_aux {K : Type*} [Field K] [NeZero (2 : K)] :
    ∀ (n : ℕ) {P : Type*} [NonUnitalCommRing P] [Module K P]
      [IsScalarTower K P P] [SMulCommClass K P P] [FiniteDimensional K P]
      {B : P →ₗ[K] P →ₗ[K] P},
      B.IsTransposedPoissonBracket →
      Module.finrank K P = n →
      IsLieNilpotent B (⊤ : Submodule K P) →
      frattiniIdeal (LinearMap.mul K P) B = ⊥ →
      ∃ A : DialgebraSubalgebra (LinearMap.mul K P) B,
        IsCompl (zeroSocle (LinearMap.mul K P) B).toSubmodule A.toSubmodule ∧
          frattiniIdeal A.restrictMul A.restrictBr = ⊥ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P _ _ _ _ _ B hB hdim hLie hphi
    let Z := zeroSocle (LinearMap.mul K P) B
    by_cases hZ : Z = ⊥
    · refine ⟨⊤, ?_, ?_⟩
      · rw [show Z.toSubmodule = ⊥ from
            (congr_arg DialgebraIdeal.toSubmodule hZ).trans DialgebraIdeal.toSubmodule_bot,
          DialgebraSubalgebra.toSubmodule_top]
        exact isCompl_bot_top
      · let topSub : DialgebraSubalgebra (LinearMap.mul K P) B := ⊤
        have htop_not : ∀ I : DialgebraIdeal topSub.restrictMul topSub.restrictBr,
            I.toSubalgebra ≤ frattiniSubalgebra topSub.restrictMul topSub.restrictBr → I = ⊥ := by
          intro I hI
          let IP : DialgebraIdeal (LinearMap.mul K P) B :=
            { toSubmodule := (topSub.mapSubtype I.toSubalgebra).toSubmodule
              mul_mem_left' := fun p {x} hx ↦ by
                rcases DialgebraSubalgebra.mem_mapSubtype.mp hx with ⟨_, hxI⟩
                exact DialgebraSubalgebra.mem_mapSubtype.mpr ⟨DialgebraSubalgebra.mem_top _,
                  DialgebraIdeal.mem_toSubalgebra.mpr
                    (I.mul_mem_left ⟨p, DialgebraSubalgebra.mem_top _⟩
                      (DialgebraIdeal.mem_toSubalgebra.mp hxI))⟩
              mul_mem_right' := fun {x} p hx ↦ by
                rcases DialgebraSubalgebra.mem_mapSubtype.mp hx with ⟨_, hxI⟩
                exact DialgebraSubalgebra.mem_mapSubtype.mpr ⟨DialgebraSubalgebra.mem_top _,
                  DialgebraIdeal.mem_toSubalgebra.mpr
                    (I.mul_mem_right ⟨p, DialgebraSubalgebra.mem_top _⟩
                      (DialgebraIdeal.mem_toSubalgebra.mp hxI))⟩
              br_mem_left' := fun p {x} hx ↦ by
                rcases DialgebraSubalgebra.mem_mapSubtype.mp hx with ⟨_, hxI⟩
                exact DialgebraSubalgebra.mem_mapSubtype.mpr ⟨DialgebraSubalgebra.mem_top _,
                  DialgebraIdeal.mem_toSubalgebra.mpr
                    (I.br_mem_left ⟨p, DialgebraSubalgebra.mem_top _⟩
                      (DialgebraIdeal.mem_toSubalgebra.mp hxI))⟩
              br_mem_right' := fun {x} p hx ↦ by
                rcases DialgebraSubalgebra.mem_mapSubtype.mp hx with ⟨_, hxI⟩
                exact DialgebraSubalgebra.mem_mapSubtype.mpr ⟨DialgebraSubalgebra.mem_top _,
                  DialgebraIdeal.mem_toSubalgebra.mpr
                    (I.br_mem_right ⟨p, DialgebraSubalgebra.mem_top _⟩
                      (DialgebraIdeal.mem_toSubalgebra.mp hxI))⟩ }
          have hIP_le : IP.toSubalgebra ≤
              topSub.mapSubtype (frattiniSubalgebra topSub.restrictMul topSub.restrictBr) := by
            intro x hx
            rcases DialgebraSubalgebra.mem_mapSubtype.mp hx with ⟨hxT, hxI⟩
            exact DialgebraSubalgebra.mem_mapSubtype.mpr ⟨hxT, hI hxI⟩
          have hIP_FP : IP.toSubalgebra ≤ frattiniSubalgebra (LinearMap.mul K P) B :=
            le_frattiniSubalgebra_of_ideal_le_subalgebra_frattini hIP_le
          have hIP_bot : IP = ⊥ :=
            eq_bot_iff.mpr (hphi ▸ le_frattiniIdeal_of_le_frattiniSubalgebra hIP_FP)
          apply DialgebraIdeal.toSubmodule_injective
          rw [DialgebraIdeal.toSubmodule_bot, eq_bot_iff]
          intro y hy
          have hy_mem : y.1 ∈ IP.toSubmodule :=
            DialgebraSubalgebra.mem_mapSubtype.mpr ⟨y.2, DialgebraIdeal.mem_toSubalgebra.mpr hy⟩
          rw [hIP_bot, DialgebraIdeal.toSubmodule_bot] at hy_mem
          rw [Submodule.mem_bot] at hy_mem ⊢
          exact Subtype.ext hy_mem
        exact htop_not _ (frattiniIdeal_le_frattiniSubalgebra _ _)
    · obtain ⟨M, hM_atom, hMZ⟩ := exists_atom_le_of_ne_bot hZ
      have hZ_ab := isAbelianSubmodule_zeroSocle (LinearMap.mul K P) B
      have hM_ab : IsAbelianSubmodule (LinearMap.mul K P) B M.toSubmodule := by
        rw [isAbelianSubmodule_iff]
        intro x hx y hy
        exact isAbelianSubmodule_iff.mp hZ_ab x
          (DialgebraIdeal.le_iff_toSubmodule_le.mp hMZ hx) y
          (DialgebraIdeal.le_iff_toSubmodule_le.mp hMZ hy)
      obtain ⟨B₁, hcompl₁, hphi₁⟩ :=
        exists_frattiniFree_compl_of_minimal_abelian_ideal hB hLie hphi hM_atom hM_ab
      let eB₁ : ↥B₁ ≃ₗ[K] ↥B₁.toSubmodule :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          invFun := fun x ↦ ⟨x.1, x.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have _ : FiniteDimensional K ↥B₁ := LinearEquiv.finiteDimensional eB₁.symm
      have hM_sub_ne : M.toSubmodule ≠ ⊥ := fun h ↦
        hM_atom.1 (DialgebraIdeal.toSubmodule_injective
          (h.trans DialgebraIdeal.toSubmodule_bot.symm))
      have hM_pos : 0 < Module.finrank K ↥M.toSubmodule :=
        Nat.pos_of_ne_zero fun h0 ↦ hM_sub_ne (Submodule.finrank_eq_zero.mp h0)
      have hB₁_lt : Module.finrank K ↥B₁ < n := by
        have hsum : Module.finrank K ↥M.toSubmodule + Module.finrank K ↥B₁.toSubmodule =
            Module.finrank K P := by
          rw [← Submodule.finrank_sup_add_finrank_inf_eq, hcompl₁.sup_eq_top,
            hcompl₁.inf_eq_bot, finrank_top, finrank_bot, add_zero]
        rw [hdim, ← LinearEquiv.finrank_eq eB₁] at hsum
        omega
      have hB₁_tp : B₁.restrictBr.IsTransposedPoissonBracket :=
        B₁.isTransposedPoissonBracket_restrictBr hB
      have hB₁_lie : IsLieNilpotent B₁.restrictBr (⊤ : Submodule K ↥B₁) := by
        rcases isLieNilpotent_iff.mp hLie with ⟨s, hs⟩
        refine isLieNilpotent_iff.mpr ⟨s, eq_bot_iff.mpr ?_⟩
        have hmap : ∀ k : ℕ,
            (lieLowerCentralSeries B₁.restrictBr (⊤ : Submodule K ↥B₁) k).map
                B₁.toSubmodule.subtype =
              lieLowerCentralSeries B B₁.toSubmodule k := by
          intro k
          induction k with
          | zero =>
            simp only [lieLowerCentralSeries_zero]
            exact Submodule.map_subtype_top B₁.toSubmodule
          | succ k ihk =>
            rw [lieLowerCentralSeries_succ, lieLowerCentralSeries_succ,
              map_bilinSpan_of_intertwine B₁.toSubmodule.subtype B₁.restrictBr B (fun _ _ ↦ rfl),
              ihk, Submodule.map_subtype_top B₁.toSubmodule]
        intro x hx
        have hx0 : (x : P) ∈ (⊥ : Submodule K P) := by
          have hle := (lieLowerCentralSeries_mono B (le_top : B₁.toSubmodule ≤ ⊤) s).trans hs.le
          rw [← eq_bot_iff.mpr hle, ← hmap s]
          exact Submodule.mem_map_of_mem hx
        rw [Submodule.mem_bot] at hx0 ⊢
        exact Subtype.ext hx0
      have hphi₁' : frattiniIdeal (LinearMap.mul K ↥B₁) B₁.restrictBr = ⊥ := by
        rwa [B₁.linearMap_mul_eq_restrictMul]
      obtain ⟨A₁, hcomplA₁, hphiA₁⟩ :=
        ih (Module.finrank K ↥B₁) hB₁_lt hB₁_tp rfl hB₁_lie hphi₁'
      let A := B₁.mapSubtype A₁
      have hZ_eq_nilA : Z.toSubmodule = assocNilRadical K P :=
        (zeroSocle_eq_nilRadical_eq_annihilator_socle hB hphi).1.trans
          (nilRadical_toSubmodule_eq_assocNilRadical hB hLie)
      let Z₁ := zeroSocle (LinearMap.mul K ↥B₁) B₁.restrictBr
      have hZ₁_eq_nilA : Z₁.toSubmodule = assocNilRadical K ↥B₁ :=
        (zeroSocle_eq_nilRadical_eq_annihilator_socle
          hB₁_tp hphi₁').1.trans
          (nilRadical_toSubmodule_eq_assocNilRadical hB₁_tp hB₁_lie)
      have hcoe_pow : ∀ (b : ↥B₁) (k : ℕ) (y : ↥B₁),
          (((leftMulOp K b ^ k) y : ↥B₁) : P) = (leftMulOp K b.1 ^ k) y.1 := by
        intro b k
        induction k with
        | zero =>
          intro _
          rfl
        | succ k ihk =>
          intro y
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, leftMulOp_apply,
            DialgebraSubalgebra.coe_mul, ihk y, leftMulOp_apply]
      have hZ₁_iff : ∀ b : ↥B₁, b ∈ Z₁.toSubmodule ↔ b.1 ∈ Z.toSubmodule := by
        intro b
        rw [hZ₁_eq_nilA, hZ_eq_nilA, mem_assocNilRadical_iff_isNilpotent,
          mem_assocNilRadical_iff_isNilpotent]
        constructor
        · rintro ⟨k, hk⟩
          have hbk1 : (leftMulOp K b.1 ^ k) b.1 = 0 := by
            rw [← hcoe_pow b k b, hk, LinearMap.zero_apply]
            rfl
          refine ⟨k + 1, ?_⟩
          apply LinearMap.ext
          intro p
          have hiter : ∀ m : ℕ, ∀ q : P,
              (leftMulOp K b.1 ^ m) (b.1 * q) = ((leftMulOp K b.1 ^ m) b.1) * q := by
            intro m
            induction m with
            | zero =>
              intro _
              rfl
            | succ m ihm =>
              intro q
              rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihm q,
                leftMulOp_apply, leftMulOp_apply, mul_assoc]
          rw [pow_succ, mul_apply_eq_comp, leftMulOp_apply, hiter k p, hbk1, zero_mul,
            LinearMap.zero_apply]
        · rintro ⟨k, hk⟩
          refine ⟨k, ?_⟩
          apply LinearMap.ext
          intro y
          apply Subtype.ext
          change (((leftMulOp K b ^ k) y : ↥B₁) : P) = 0
          rw [hcoe_pow b k y, hk, LinearMap.zero_apply]
      refine ⟨A, ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩, ?_⟩
      · rw [eq_bot_iff]
        rintro x ⟨hxZ, hxA⟩
        rcases DialgebraSubalgebra.mem_mapSubtype.mp hxA with ⟨hxB₁, hxA₁⟩
        have hxZ₁ : (⟨x, hxB₁⟩ : ↥B₁) ∈ Z₁.toSubmodule := (hZ₁_iff ⟨x, hxB₁⟩).mpr hxZ
        have hmem : (⟨x, hxB₁⟩ : ↥B₁) ∈ Z₁.toSubmodule ⊓ A₁.toSubmodule := ⟨hxZ₁, hxA₁⟩
        rw [hcomplA₁.inf_eq_bot] at hmem
        rw [Submodule.mem_bot] at hmem ⊢
        exact congr_arg Subtype.val hmem
      · rw [eq_top_iff]
        intro p _
        have hp_sup : p ∈ M.toSubmodule ⊔ B₁.toSubmodule := hcompl₁.sup_eq_top ▸ trivial
        rcases Submodule.mem_sup.mp hp_sup with ⟨m, hm, b, hb, rfl⟩
        have hb_sup : (⟨b, hb⟩ : ↥B₁) ∈ Z₁.toSubmodule ⊔ A₁.toSubmodule :=
          hcomplA₁.sup_eq_top ▸ trivial
        rcases Submodule.mem_sup.mp hb_sup with ⟨z₁, hz₁, a₁, ha₁, hza⟩
        have hzP : z₁.1 ∈ Z.toSubmodule := (hZ₁_iff z₁).mp hz₁
        have haP : a₁.1 ∈ A.toSubmodule :=
          DialgebraSubalgebra.mem_mapSubtype.mpr ⟨a₁.2, ha₁⟩
        have hmZ : m ∈ Z.toSubmodule := DialgebraIdeal.le_iff_toSubmodule_le.mp hMZ hm
        have hb_eq : b = z₁.1 + a₁.1 := (congr_arg Subtype.val hza).symm
        have hp_eq : m + b = (m + z₁.1) + a₁.1 := by
          rw [hb_eq]
          abel
        rw [hp_eq]
        exact Submodule.add_mem_sup (Z.add_mem hmZ hzP) haP
      · let isoFun : ↥A → ↥A₁ := fun x ↦
          ⟨⟨x.1, B₁.mapSubtype_le A₁ x.2⟩,
            by
              rcases DialgebraSubalgebra.mem_mapSubtype.mp x.2 with ⟨_, hxA₁⟩
              exact hxA₁⟩
        let invFunA : ↥A₁ → ↥A := fun y ↦
          ⟨y.1.1, DialgebraSubalgebra.mem_mapSubtype.mpr ⟨y.1.2, y.2⟩⟩
        let mapSubToA₁ : DialgebraSubalgebra A.restrictMul A.restrictBr →
            DialgebraSubalgebra A₁.restrictMul A₁.restrictBr := fun S ↦
          { toSubmodule :=
              { carrier := {y : ↥A₁ | invFunA y ∈ S}
                zero_mem' := S.zero_mem
                add_mem' := fun {u v} hu hv ↦ S.add_mem hu hv
                smul_mem' := fun c {u} hu ↦ S.smul_mem c hu }
            mul_mem' := fun {u v} hu hv ↦ S.mul_mem hu hv
            br_mem' := fun {u v} hu hv ↦ S.br_mem hu hv }
        let mapSubToA : DialgebraSubalgebra A₁.restrictMul A₁.restrictBr →
            DialgebraSubalgebra A.restrictMul A.restrictBr := fun T ↦
          { toSubmodule :=
              { carrier := {x : ↥A | isoFun x ∈ T}
                zero_mem' := T.zero_mem
                add_mem' := fun {u v} hu hv ↦ T.add_mem hu hv
                smul_mem' := fun c {u} hu ↦ T.smul_mem c hu }
            mul_mem' := fun {u v} hu hv ↦ T.mul_mem hu hv
            br_mem' := fun {u v} hu hv ↦ T.br_mem hu hv }
        have hcoatom_A₁ : ∀ T : DialgebraSubalgebra A₁.restrictMul A₁.restrictBr,
            IsCoatom T → IsCoatom (mapSubToA T) := by
          intro T hT
          refine ⟨fun htop ↦ hT.1 ?_, fun S hST ↦ ?_⟩
          · ext y
            simp only [DialgebraSubalgebra.mem_top, iff_true]
            have hmem : invFunA y ∈ mapSubToA T := htop ▸ DialgebraSubalgebra.mem_top _
            exact hmem
          · have hlt : T < mapSubToA₁ S := by
              refine lt_of_le_of_ne (fun y hy ↦ hST.le hy) fun heq ↦ hST.ne ?_
              ext x
              change isoFun x ∈ T ↔ x ∈ S
              rw [heq]
              rfl
            have htop := hT.2 (mapSubToA₁ S) hlt
            ext x
            simp only [DialgebraSubalgebra.mem_top, iff_true]
            have hmem : isoFun x ∈ mapSubToA₁ S := htop ▸ DialgebraSubalgebra.mem_top _
            exact hmem
        let I_A := frattiniIdeal A.restrictMul A.restrictBr
        let I_A₁ : DialgebraIdeal A₁.restrictMul A₁.restrictBr :=
          { toSubmodule := (mapSubToA₁ I_A.toSubalgebra).toSubmodule
            mul_mem_left' := fun a {y} hy ↦ I_A.mul_mem_left (invFunA a) hy
            mul_mem_right' := fun {y} a hy ↦ I_A.mul_mem_right (invFunA a) hy
            br_mem_left' := fun a {y} hy ↦ I_A.br_mem_left (invFunA a) hy
            br_mem_right' := fun {y} a hy ↦ I_A.br_mem_right (invFunA a) hy }
        have hIA₁_le : I_A₁.toSubalgebra ≤
            frattiniSubalgebra A₁.restrictMul A₁.restrictBr := by
          intro y hy
          change y ∈ frattiniSubalgebra A₁.restrictMul A₁.restrictBr
          rw [mem_frattiniSubalgebra]
          intro T hT
          have hx_FA : invFunA y ∈ frattiniSubalgebra A.restrictMul A.restrictBr :=
            frattiniIdeal_le_frattiniSubalgebra _ _ hy
          exact (mem_frattiniSubalgebra.mp hx_FA) (mapSubToA T) (hcoatom_A₁ T hT)
        have hIA₁_bot : I_A₁ = ⊥ :=
          eq_bot_iff.mpr (hphiA₁ ▸ le_frattiniIdeal_of_le_frattiniSubalgebra hIA₁_le)
        apply DialgebraIdeal.toSubmodule_injective
        rw [DialgebraIdeal.toSubmodule_bot, eq_bot_iff]
        intro x hx
        have hx_mem : isoFun x ∈ I_A₁.toSubmodule := hx
        rw [hIA₁_bot, DialgebraIdeal.toSubmodule_bot] at hx_mem
        rw [Submodule.mem_bot] at hx_mem ⊢
        exact congr_arg invFunA hx_mem

variable {K P : Type*} [Field K] [NeZero (2 : K)] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

/-- **Corollary 4.26 (`\label{freecor1}`, `Jin_Hong_4_27__arxiv.tex:L1048-1050`)**: in a
finite-dimensional Lie-nilpotent transposed Poisson algebra `(P, ·, B)` with `φ(P) = 0`, there
exists a subalgebra `A` such that `P = Zsoc(P) ∔ A` and `φ(A) = ⊥`. -/
theorem exists_frattiniFree_compl_zeroSocle [FiniteDimensional K P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hLie : IsLieNilpotent B (⊤ : Submodule K P))
    (hphi : frattiniIdeal (LinearMap.mul K P) B = ⊥) :
    ∃ A : DialgebraSubalgebra (LinearMap.mul K P) B,
      IsCompl (zeroSocle (LinearMap.mul K P) B).toSubmodule A.toSubmodule ∧
        frattiniIdeal A.restrictMul A.restrictBr = ⊥ :=
  exists_frattiniFree_compl_zeroSocle_aux (Module.finrank K P) hB rfl hLie hphi

/-- **Corollary 4.27 (`\label{freecor2}`, `Jin_Hong_4_27__arxiv.tex:L1058-1060`)**: in a
finite-dimensional Lie-nilpotent transposed Poisson algebra `(P, ·, B)` with `φ(P) = 0`, there
exists a subalgebra `U` such that `P = Nil_A(P) ∔ U` and `[U, U] = 0`. -/
theorem exists_lieAbelian_compl_assocNilRadical [FiniteDimensional K P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hLie : IsLieNilpotent B (⊤ : Submodule K P))
    (hphi : frattiniIdeal (LinearMap.mul K P) B = ⊥) :
    ∃ U : DialgebraSubalgebra (LinearMap.mul K P) B,
      IsCompl (assocNilRadical K P) U.toSubmodule ∧
        bilinSpan B U.toSubmodule U.toSubmodule = ⊥ := by
  obtain ⟨U, hcompl, _⟩ := exists_frattiniFree_compl_zeroSocle hB hLie hphi
  have hZ_eq_nilA : (zeroSocle (LinearMap.mul K P) B).toSubmodule = assocNilRadical K P :=
    (zeroSocle_eq_nilRadical_eq_annihilator_socle hB hphi).1.trans
      (nilRadical_toSubmodule_eq_assocNilRadical hB hLie)
  refine ⟨U, hZ_eq_nilA ▸ hcompl, ?_⟩
  rw [bilinSpan_eq_bot_iff]
  intro u₁ hu₁ u₂ hu₂
  have hbr_nil : B u₁ u₂ ∈ assocNilRadical K P := by
    rw [← nilRadical_toSubmodule_eq_assocNilRadical hB hLie]
    have hbr_mem : B u₁ u₂ ∈ (brIdeal hB ⊤ ⊤).toSubmodule := by
      rw [toSubmodule_brIdeal, DialgebraIdeal.toSubmodule_top]
      exact apply_mem_bilinSpan trivial trivial
    exact DialgebraIdeal.le_iff_toSubmodule_le.mp
      (le_nilRadical_of_isDialgebraNilpotent (isDialgebraNilpotent_derivedLieIdeal hB hLie))
      hbr_mem
  have hbr_U : B u₁ u₂ ∈ U.toSubmodule := U.br_mem hu₁ hu₂
  have hmem : B u₁ u₂ ∈ (zeroSocle (LinearMap.mul K P) B).toSubmodule ⊓ U.toSubmodule :=
    ⟨hZ_eq_nilA.symm ▸ hbr_nil, hbr_U⟩
  rw [hcompl.inf_eq_bot] at hmem
  exact (Submodule.mem_bot K).mp hmem

end ZeroSocleCompl

end Papers.arxiv_2604_25586
