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

public import Papers.arxiv_2604_25586.FrattiniBasic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Frattini Subalgebras of Nilpotent Transposed Poisson Algebras

This module formalizes Section 4.2 of Jin and Hong (`arXiv:2604.25586v2`) under standard Lean
axioms: subalgebra closure of normalizers, idealness of maximal subalgebras and `F(P) = φ(P) = J(P)`
in nilpotent transposed Poisson algebras, Peirce decompositions when all maximal subalgebras are
ideals, equality `F(P) = P^1` as a characterization of nilpotency among finite-dimensional
Lie-nilpotent transposed Poisson algebras, nilpotent-radical lower bounds on `φ(P)`, and Frattini
series / Frattini index bounds.

## Main declarations

- `Papers.«arxiv-2604.25586».normalizerSubalgebra`: Lemma 4.8 (`\label{normalizerlem}`).
- `Papers.«arxiv-2604.25586».maximal_subalgebra_is_ideal_of_nilpotent`,
  `Papers.«arxiv-2604.25586».frattiniIdeal_toSubalgebra_eq_frattiniSubalgebra_of_nilpotent`,
  `Papers.«arxiv-2604.25586».frattiniIdeal_eq_maxIdealInf_of_nilpotent`: Theorem 4.9
  (`\label{nil-all}`).
- `Papers.«arxiv-2604.25586».isAssocNilpotent_or_idempotent_decomp_of_coatom_ideal`,
  `Papers.«arxiv-2604.25586».oneSubIdempotentIdeal_of_coatom_ideal`: Theorem 4.11
  (`\label{allthm1}`) and Remark 4.12 (`\label{allthmremark1}`).
- `Papers.«arxiv-2604.25586».coatom_is_ideal_iff_nilpotent_or_principal_decomp`: Corollary 4.13
  (`\label{allcor1}`).
- `Papers.«arxiv-2604.25586».frattiniSubalgebra_eq_derived_of_nilpotent`: Theorem 4.15
  (`\label{nilFP}`).
- `Papers.«arxiv-2604.25586».derived_nilRadical_le_inf_frattiniSubalgebra`,
  `Papers.«arxiv-2604.25586».nilRadical_inf_frattiniSubalgebra_le_frattiniIdeal`: Corollary 4.18
  (`\label{F(P)lower bounds-Nil}`).
- `Papers.«arxiv-2604.25586».frattiniIndex_le_finrank`,
  `Papers.«arxiv-2604.25586».frattiniSeries_le_derivedSeries_of_nilpotent`,
  `Papers.«arxiv-2604.25586».frattiniIndex_le_solvableIndex_of_nilpotent`: Corollary 4.20
  (L951–955).
- `Papers.«arxiv-2604.25586».isDialgebraNilpotent_of_frattiniSubalgebra_eq_derived`: Theorem 4.21
  (`\label{FP-Pnil}`).

## Source correspondence

From `Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v2`, §4.2):
- Lemma `\label{normalizerlem}` (L821–823): `normalizerSubalgebra`.
- Theorem `\label{nil-all}` (L844–846): `maximal_subalgebra_is_ideal_of_nilpotent`,
  `frattiniIdeal_toSubalgebra_eq_frattiniSubalgebra_of_nilpotent`,
  `frattiniIdeal_eq_maxIdealInf_of_nilpotent`.
- Theorem `\label{allthm1}` (L862–864) & Remark `\label{allthmremark1}` (L878–880):
  `isAssocNilpotent_or_idempotent_decomp_of_coatom_ideal`,
  `oneSubIdempotentIdeal_of_coatom_ideal`.
- Corollary `\label{allcor1}` (L882–884): `coatom_is_ideal_iff_nilpotent_or_principal_decomp`.
- Theorem `\label{nilFP}` (L906–908): `frattiniSubalgebra_eq_derived_of_nilpotent`.
- Corollary `\label{F(P)lower bounds-Nil}` (L934–936):
  `derived_nilRadical_le_inf_frattiniSubalgebra`,
  `nilRadical_inf_frattiniSubalgebra_le_frattiniIdeal`.
- Corollary 4.20 (L953–955): `frattiniSeries_le_derivedSeries_of_nilpotent`,
  `frattiniIndex_le_solvableIndex_of_nilpotent`.
- Theorem `\label{FP-Pnil}` (L967–969): `isDialgebraNilpotent_of_frattiniSubalgebra_eq_derived`.

## Formalization notes

Corollary `\label{F(P)lower bounds-Nil}` invokes `Nil(P)` (defined for finite-dimensional
transposed Poisson algebras in §3.2, L668) and Lemma `\label{Frattiniideallem1}`, so it carries
`[FiniteDimensional K P]`.
-/

@[expose] public section

namespace Papers.arxiv_2604_25586

/-! ### 1. Normalizers and Nilpotent Maximal Subalgebras (Lemma 4.8 & Theorem 4.9) -/

section NormalizerAndNilAll

/-- In any nilpotent dialgebra `(P, M, B)`, every proper subalgebra `A < ⊤` is strictly contained
in its normalizer `N(A)`. -/
theorem lt_normalizer_of_lt_top_of_nilpotent {K P : Type*} [CommRing K] [AddCommGroup P]
    [Module K P] {M B : P →ₗ[K] P →ₗ[K] P}
    (hnil : IsDialgebraNilpotent M B (⊤ : Submodule K P))
    {A : DialgebraSubalgebra M B} (hA : A < ⊤) :
    A.toSubmodule < normalizer M B A := by
  classical
  have hle : A.toSubmodule ≤ normalizer M B A := fun x hx ↦
    mem_normalizer.mpr fun a ha ↦
      ⟨A.mul_mem ha hx, A.mul_mem hx ha, A.br_mem ha hx, A.br_mem hx ha⟩
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hex : ∃ m : ℕ, lowerCentralSeries M B ⊤ m ≤ A.toSubmodule := by
    rcases isDialgebraNilpotent_iff.mp hnil with ⟨m, hm⟩
    exact ⟨m, hm.le.trans bot_le⟩
  let k := Nat.find hex
  have hk_spec : lowerCentralSeries M B ⊤ k ≤ A.toSubmodule := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hkeq, lowerCentralSeries_zero] at hk_spec
    exact hA.ne (DialgebraSubalgebra.toSubmodule_injective
      ((top_le_iff.mp hk_spec).trans DialgebraSubalgebra.toSubmodule_top.symm))
  have hprev : ¬ lowerCentralSeries M B ⊤ (k - 1) ≤ A.toSubmodule :=
    Nat.find_min hex (Nat.sub_lt hk_pos Nat.zero_lt_one)
  have hex_x : ∃ x ∈ lowerCentralSeries M B ⊤ (k - 1), x ∉ A := by
    by_contra hall
    push Not at hall
    exact hprev hall
  obtain ⟨x, hx_mem, hx_not_A⟩ := hex_x
  have hx_norm : x ∈ normalizer M B A := by
    rw [mem_normalizer]
    intro a _
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk_pos
    have h0 : bilinSpan M (lowerCentralSeries M B ⊤ 0) (lowerCentralSeries M B ⊤ (k - 1 - 0)) ⊔
        bilinSpan B (lowerCentralSeries M B ⊤ 0) (lowerCentralSeries M B ⊤ (k - 1 - 0)) ≤
        lowerCentralSeries M B ⊤ k := by
      rw [← hk_eq, lowerCentralSeries_succ]
      exact le_iSup_of_le ⟨0, Nat.zero_lt_succ (k - 1)⟩ le_rfl
    have hm : bilinSpan M (lowerCentralSeries M B ⊤ (k - 1))
          (lowerCentralSeries M B ⊤ (k - 1 - (k - 1))) ⊔
        bilinSpan B (lowerCentralSeries M B ⊤ (k - 1))
          (lowerCentralSeries M B ⊤ (k - 1 - (k - 1))) ≤
        lowerCentralSeries M B ⊤ k := by
      rw [← hk_eq, lowerCentralSeries_succ]
      exact le_iSup_of_le ⟨k - 1, Nat.lt_succ_self (k - 1)⟩ le_rfl
    simp only [Nat.sub_zero, Nat.sub_self, lowerCentralSeries_zero] at h0 hm
    exact ⟨hk_spec (h0 (Submodule.mem_sup_left (apply_mem_bilinSpan trivial hx_mem))),
      hk_spec (hm (Submodule.mem_sup_left (apply_mem_bilinSpan hx_mem trivial))),
      hk_spec (h0 (Submodule.mem_sup_right (apply_mem_bilinSpan trivial hx_mem))),
      hk_spec (hm (Submodule.mem_sup_right (apply_mem_bilinSpan hx_mem trivial)))⟩
  rw [← heq] at hx_norm
  exact hx_not_A hx_norm

section TPNormalizer

variable {K P : Type*} [Field K] [NeZero (2 : K)] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

omit [IsScalarTower K P P] [SMulCommClass K P P] in
private lemma inv_two_mem {U : Submodule K P} {x : P} (hx : (2 : ℕ) • x ∈ U) : x ∈ U := by
  have h2 : (2 : K) • x ∈ U := by
    rwa [← Nat.cast_ofNat (n := 2) (R := K), Nat.cast_smul_eq_nsmul]
  have := U.smul_mem (2 : K)⁻¹ h2
  rwa [inv_smul_smul₀ (NeZero.ne (2 : K))] at this

/-- **Lemma 4.8 (`\label{normalizerlem}`, `Jin_Hong_4_27__arxiv.tex:L821-823`)**: for any subalgebra
`A` of a transposed Poisson algebra `(P, ·, B)`, the normalizer `N(A)` is a subalgebra of `P`. -/
def normalizerSubalgebra {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (A : DialgebraSubalgebra (LinearMap.mul K P) B) :
    DialgebraSubalgebra (LinearMap.mul K P) B where
  toSubmodule := normalizer (LinearMap.mul K P) B A
  mul_mem' {x y} hx hy := by
    change x ∈ normalizer (LinearMap.mul K P) B A at hx
    change y ∈ normalizer (LinearMap.mul K P) B A at hy
    change x * y ∈ normalizer (LinearMap.mul K P) B A
    rw [mem_normalizer] at hx hy ⊢
    intro a ha
    simp only [LinearMap.mul_apply']
    have h1 : a * (x * y) ∈ A := by
      rw [mul_comm, mul_assoc]
      exact (hx (y * a) (hy a ha).2.1).2.1
    have h2 : (x * y) * a ∈ A := mul_comm a (x * y) ▸ h1
    have h4 : B (x * y) a ∈ A := by
      have htl := hB.transposedLeibniz y a x
      have heq : B (x * y) a = (2 : ℕ) • (x * B y a) - B y (x * a) :=
        eq_sub_of_add_eq htl.symm
      rw [heq]
      exact A.sub_mem (A.toSubmodule.nsmul_mem (hx (B y a) (hy a ha).2.2.2).2.1 2)
        (hy (x * a) (hx a ha).2.1).2.2.2
    have h3 : B a (x * y) ∈ A := by
      rw [hB.skew]
      exact A.neg_mem h4
    exact ⟨h1, h2, h3, h4⟩
  br_mem' {x y} hx hy := by
    change x ∈ normalizer (LinearMap.mul K P) B A at hx
    change y ∈ normalizer (LinearMap.mul K P) B A at hy
    change B x y ∈ normalizer (LinearMap.mul K P) B A
    rw [mem_normalizer] at hx hy ⊢
    intro a ha
    simp only [LinearMap.mul_apply']
    have h1 : a * B x y ∈ A := by
      refine inv_two_mem ?_
      rw [hB.transposedLeibniz x y a]
      exact A.add_mem (hy (a * x) (hx a ha).1).2.2.1 (hx (a * y) (hy a ha).1).2.2.2
    have h2 : B x y * a ∈ A := mul_comm a (B x y) ▸ h1
    have h4 : B (B x y) a ∈ A := by
      have hjac := hB.jacobi x y a
      rw [hB.skew a (B x y)] at hjac
      have heq : B (B x y) a = B x (B y a) + B y (B a x) :=
        eq_of_sub_eq_zero (by
          calc B (B x y) a - (B x (B y a) + B y (B a x))
              = -(B x (B y a) + B y (B a x) + -B (B x y) a) := by abel
            _ = 0 := by rw [hjac, neg_zero])
      rw [heq]
      exact A.add_mem (hx (B y a) (hy a ha).2.2.2).2.2.2 (hy (B a x) (hx a ha).2.2.1).2.2.2
    have h3 : B a (B x y) ∈ A := by
      rw [hB.skew]
      exact A.neg_mem h4
    exact ⟨h1, h2, h3, h4⟩

/-- Underlying submodule of `normalizerSubalgebra` is `normalizer`. -/
@[simp]
theorem toSubmodule_normalizerSubalgebra {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (A : DialgebraSubalgebra (LinearMap.mul K P) B) :
    (normalizerSubalgebra hB A).toSubmodule = normalizer (LinearMap.mul K P) B A :=
  rfl

/-- **Theorem 4.9 (`\label{nil-all}`, `Jin_Hong_4_27__arxiv.tex:L844-846`, part 1)**: in a nilpotent
transposed Poisson algebra `(P, ·, B)`, every maximal subalgebra `M` is an ideal of `P`. -/
theorem maximal_subalgebra_is_ideal_of_nilpotent {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket)
    (hnil : IsDialgebraNilpotent (LinearMap.mul K P) B (⊤ : Submodule K P))
    {M : DialgebraSubalgebra (LinearMap.mul K P) B} (hM : IsCoatom M) :
    ∃ I : DialgebraIdeal (LinearMap.mul K P) B, I.toSubalgebra = M := by
  have hlt : M < normalizerSubalgebra hB M :=
    lt_normalizer_of_lt_top_of_nilpotent hnil (lt_top_iff_ne_top.mpr hM.1)
  have htop : normalizerSubalgebra hB M = ⊤ := hM.2 (normalizerSubalgebra hB M) hlt
  have hnorm : ∀ p : P, p ∈ normalizer (LinearMap.mul K P) B M := fun p ↦ by
    change p ∈ normalizerSubalgebra hB M
    rw [htop]
    exact DialgebraSubalgebra.mem_top p
  refine ⟨mkTPIdeal hB M.toSubmodule
    (fun p x hx ↦ (mem_normalizer.mp (hnorm p) x hx).2.1)
    (fun p x hx ↦ (mem_normalizer.mp (hnorm p) x hx).2.2.2), ?_⟩
  ext x
  rfl

/-- Whenever all maximal subalgebras of a dialgebra `(P, M, B)` are ideals, `(φ(P)).toSubalgebra =
F(P)`. -/
theorem frattiniIdeal_toSubalgebra_eq_of_coatom_ideal {R Q : Type*} [CommRing R] [AddCommGroup Q]
    [Module R Q] {M B : Q →ₗ[R] Q →ₗ[R] Q}
    (hall : ∀ A : DialgebraSubalgebra M B, IsCoatom A →
      ∃ I : DialgebraIdeal M B, I.toSubalgebra = A) :
    (frattiniIdeal M B).toSubalgebra = frattiniSubalgebra M B := by
  refine le_antisymm (frattiniIdeal_le_frattiniSubalgebra M B) ?_
  let F := frattiniSubalgebra M B
  have hmul_l : ∀ p : Q, ∀ x ∈ F, M p x ∈ F := by
    intro p x hx
    rw [mem_frattiniSubalgebra] at hx ⊢
    intro A hA
    obtain ⟨I, hIA⟩ := hall A hA
    rw [← hIA, DialgebraIdeal.mem_toSubalgebra]
    exact I.mul_mem_left p (DialgebraIdeal.mem_toSubalgebra.mp (hIA ▸ hx A hA))
  have hmul_r : ∀ x ∈ F, ∀ p : Q, M x p ∈ F := by
    intro x hx p
    rw [mem_frattiniSubalgebra] at hx ⊢
    intro A hA
    obtain ⟨I, hIA⟩ := hall A hA
    rw [← hIA, DialgebraIdeal.mem_toSubalgebra]
    exact I.mul_mem_right p (DialgebraIdeal.mem_toSubalgebra.mp (hIA ▸ hx A hA))
  have hbr_l : ∀ p : Q, ∀ x ∈ F, B p x ∈ F := by
    intro p x hx
    rw [mem_frattiniSubalgebra] at hx ⊢
    intro A hA
    obtain ⟨I, hIA⟩ := hall A hA
    rw [← hIA, DialgebraIdeal.mem_toSubalgebra]
    exact I.br_mem_left p (DialgebraIdeal.mem_toSubalgebra.mp (hIA ▸ hx A hA))
  have hbr_r : ∀ x ∈ F, ∀ p : Q, B x p ∈ F := by
    intro x hx p
    rw [mem_frattiniSubalgebra] at hx ⊢
    intro A hA
    obtain ⟨I, hIA⟩ := hall A hA
    rw [← hIA, DialgebraIdeal.mem_toSubalgebra]
    exact I.br_mem_right p (DialgebraIdeal.mem_toSubalgebra.mp (hIA ▸ hx A hA))
  let IF : DialgebraIdeal M B :=
    { toSubmodule := F.toSubmodule
      mul_mem_left' := fun p {_} hx ↦ hmul_l p _ hx
      mul_mem_right' := fun {_} p hx ↦ hmul_r _ hx p
      br_mem_left' := fun p {_} hx ↦ hbr_l p _ hx
      br_mem_right' := fun {_} p hx ↦ hbr_r _ hx p }
  have hle : IF ≤ frattiniIdeal M B := le_frattiniIdeal_of_le_frattiniSubalgebra le_rfl
  exact hle

/-- **Theorem 4.9 (`\label{nil-all}`, `Jin_Hong_4_27__arxiv.tex:L844-846`, part 2)**: in a nilpotent
transposed Poisson algebra `(P, ·, B)`, `φ(P) = F(P)`. -/
theorem frattiniIdeal_toSubalgebra_eq_frattiniSubalgebra_of_nilpotent {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket)
    (hnil : IsDialgebraNilpotent (LinearMap.mul K P) B (⊤ : Submodule K P)) :
    (frattiniIdeal (LinearMap.mul K P) B).toSubalgebra =
      frattiniSubalgebra (LinearMap.mul K P) B :=
  frattiniIdeal_toSubalgebra_eq_of_coatom_ideal fun _ hA ↦
    maximal_subalgebra_is_ideal_of_nilpotent hB hnil hA

/-- **Theorem 4.9 (`\label{nil-all}`, `Jin_Hong_4_27__arxiv.tex:L844-846`, part 3)**: in a nilpotent
transposed Poisson algebra `(P, ·, B)`, `φ(P) = J(P)` (so `F(P) = φ(P) = J(P)`). -/
theorem frattiniIdeal_eq_maxIdealInf_of_nilpotent {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket)
    (hnil : IsDialgebraNilpotent (LinearMap.mul K P) B (⊤ : Submodule K P)) :
    frattiniIdeal (LinearMap.mul K P) B = maxIdealInf (LinearMap.mul K P) B := by
  have hcoatom_iff : ∀ I : DialgebraIdeal (LinearMap.mul K P) B,
      IsCoatom I ↔ IsCoatom I.toSubalgebra := by
    intro I
    constructor
    · intro hI
      have hQ_nil : IsDialgebraNilpotent (QuotientDialgebra.mul I) (QuotientDialgebra.br I) ⊤ :=
        isDialgebraNilpotent_quotient I hnil
      have hBQ : (QuotientDialgebra.br I).IsTransposedPoissonBracket :=
        QuotientDialgebra.isTransposedPoissonBracket_br hB
      let D1 := lowerCentralSeriesIdeal hBQ
        (⊤ : DialgebraIdeal (LinearMap.mul K (QuotientDialgebra I)) (QuotientDialgebra.br I)) 1
      let J1 := QuotientDialgebra.comapIdeal I D1
      have hI_le_J1 : I ≤ J1 := by
        intro x hx
        change QuotientDialgebra.mkQ I x ∈ D1.toSubmodule
        rw [QuotientDialgebra.mkQ_eq_zero_iff.mpr hx]
        exact D1.zero_mem
      have hJ1_ne_top : J1 ≠ ⊤ := by
        intro hJ1_top
        have hD1_top : lowerCentralSeries (LinearMap.mul K (QuotientDialgebra I))
            (QuotientDialgebra.br I) ⊤ 1 = ⊤ := by
          rw [eq_top_iff]
          intro q _
          obtain ⟨x, rfl⟩ := QuotientDialgebra.mkQ_surjective I q
          have hxJ1 : x ∈ J1 := hJ1_top ▸ DialgebraIdeal.mem_top x
          have hmem : QuotientDialgebra.mkQ I x ∈ D1.toSubmodule :=
            QuotientDialgebra.mem_comapIdeal.mp hxJ1
          simpa [D1] using hmem
        have hind : ∀ k : ℕ, lowerCentralSeries (LinearMap.mul K (QuotientDialgebra I))
            (QuotientDialgebra.br I) ⊤ k = ⊤ := by
          intro k
          induction k with
          | zero => exact lowerCentralSeries_zero _ _ ⊤
          | succ m ihm =>
            have hsucc := lowerCentralSeries_succ_eq hBQ
              (⊤ : DialgebraSubalgebra (LinearMap.mul K (QuotientDialgebra I))
                (QuotientDialgebra.br I)) m
            rw [DialgebraSubalgebra.toSubmodule_top] at hsucc
            rw [hsucc, ihm, ← lowerCentralSeries_one, hD1_top]
        rcases isDialgebraNilpotent_iff.mp hQ_nil with ⟨m, hm⟩
        rw [ QuotientDialgebra.linearMap_mul_eq_mul I ] at hind
        have htop_bot : (⊤ : Submodule K (QuotientDialgebra I)) = ⊥ :=
          (hind m).symm.trans hm
        apply hI.1
        ext x
        simp only [DialgebraIdeal.mem_top, iff_true]
        rw [← QuotientDialgebra.mkQ_eq_zero_iff, ← Submodule.mem_bot K, ← htop_bot]
        trivial
      have hJ1_eq_I : J1 = I := by
        by_contra hne
        exact hJ1_ne_top (hI.2 J1 (lt_of_le_of_ne hI_le_J1 (Ne.symm hne)))
      have hQ_abel : ∀ q₁ q₂ : QuotientDialgebra I,
          q₁ * q₂ = 0 ∧ QuotientDialgebra.br I q₁ q₂ = 0 := by
        intro q₁ q₂
        have hm1 : q₁ * q₂ ∈ lowerCentralSeries (LinearMap.mul K (QuotientDialgebra I))
            (QuotientDialgebra.br I) ⊤ 1 := by
          rw [lowerCentralSeries_one]
          exact Submodule.mem_sup_left (apply_mem_bilinSpan trivial trivial)
        have hm2 : QuotientDialgebra.br I q₁ q₂ ∈ lowerCentralSeries
              (LinearMap.mul K (QuotientDialgebra I)) (QuotientDialgebra.br I) ⊤ 1 := by
          rw [lowerCentralSeries_one]
          exact Submodule.mem_sup_right (apply_mem_bilinSpan trivial trivial)
        have h0 : ∀ q ∈ lowerCentralSeries (LinearMap.mul K (QuotientDialgebra I))
            (QuotientDialgebra.br I) ⊤ 1, q = 0 := by
          intro q hq
          obtain ⟨y, rfl⟩ := QuotientDialgebra.mkQ_surjective I q
          have hyJ1 : y ∈ J1 := by
            change QuotientDialgebra.mkQ I y ∈ D1.toSubmodule
            simpa [D1] using hq
          rw [hJ1_eq_I] at hyJ1
          exact QuotientDialgebra.mkQ_eq_zero_iff.mpr hyJ1
        exact ⟨h0 _ hm1, h0 _ hm2⟩
      refine ⟨fun htop ↦ hI.1 (by
          ext x
          have : x ∈ I.toSubalgebra := htop ▸ DialgebraSubalgebra.mem_top x
          simpa using this),
        fun A hIA ↦ ?_⟩
      have hex_y : ∃ y ∈ A, y ∉ I := by
        by_contra hall
        push Not at hall
        exact hIA.ne (le_antisymm hIA.le hall)
      obtain ⟨y, hyA, hyI⟩ := hex_y
      let Jy : DialgebraIdeal (QuotientDialgebra.mul I) (QuotientDialgebra.br I) :=
        { toSubmodule := K ∙ QuotientDialgebra.mkQ I y
          mul_mem_left' := fun p {q} _ ↦ by
            change p * q ∈ _
            rw [(hQ_abel p q).1]
            exact Submodule.zero_mem _
          mul_mem_right' := fun {q} p _ ↦ by
            change q * p ∈ _
            rw [(hQ_abel q p).1]
            exact Submodule.zero_mem _
          br_mem_left' := fun p {q} _ ↦ by
            rw [(hQ_abel p q).2]
            exact Submodule.zero_mem _
          br_mem_right' := fun {q} p _ ↦ by
            rw [(hQ_abel q p).2]
            exact Submodule.zero_mem _ }
      let Iy := QuotientDialgebra.comapIdeal I Jy
      have hI_lt_Iy : I < Iy := by
        refine lt_of_le_of_ne (fun x hx ↦ ?_) fun heq ↦ hyI ?_
        · rw [DialgebraIdeal.mem_toSubmodule, QuotientDialgebra.mem_comapIdeal,
            QuotientDialgebra.mkQ_eq_zero_iff.mpr hx]
          exact Jy.zero_mem
        · have hyIy : y ∈ Iy := QuotientDialgebra.mem_comapIdeal.mpr
            (Submodule.mem_span_singleton_self _)
          rwa [← heq] at hyIy
      have hIy_top : Iy = ⊤ := hI.2 Iy hI_lt_Iy
      ext z
      simp only [DialgebraSubalgebra.mem_top, iff_true]
      have hzIy : z ∈ Iy := hIy_top ▸ DialgebraIdeal.mem_top z
      have hzmk : QuotientDialgebra.mkQ I z ∈ (K ∙ QuotientDialgebra.mkQ I y) :=
        QuotientDialgebra.mem_comapIdeal.mp hzIy
      rcases Submodule.mem_span_singleton.mp hzmk with ⟨c, hc⟩
      have hdiff_I : z - c • y ∈ I := by
        rw [← QuotientDialgebra.mkQ_eq_zero_iff, map_sub, map_smul, ← hc, sub_self]
      have heq_z : z = (z - c • y) + c • y := by abel
      rw [heq_z]
      exact A.add_mem (hIA.le (DialgebraIdeal.mem_toSubalgebra.mpr hdiff_I)) (A.smul_mem c hyA)
    · intro hsub
      refine ⟨fun htop ↦ hsub.1 ?_, fun J hIJ ↦ ?_⟩
      · rw [htop]
        ext x
        simp
      · have hlt : I.toSubalgebra < J.toSubalgebra := hIJ
        have hJtop : J.toSubalgebra = ⊤ := hsub.2 J.toSubalgebra hlt
        ext x
        have hx : x ∈ J.toSubalgebra := hJtop ▸ DialgebraSubalgebra.mem_top x
        simpa using hx
  ext x
  have hF := congr_arg (fun S ↦ x ∈ S)
    (frattiniIdeal_toSubalgebra_eq_frattiniSubalgebra_of_nilpotent hB hnil)
  simp only [DialgebraIdeal.mem_toSubalgebra, mem_frattiniSubalgebra, mem_maxIdealInf] at hF ⊢
  rw [hF]
  constructor
  · intro h I hI
    exact DialgebraIdeal.mem_toSubalgebra.mp (h I.toSubalgebra ((hcoatom_iff I).mp hI))
  · intro h M hM
    obtain ⟨I, rfl⟩ := maximal_subalgebra_is_ideal_of_nilpotent hB hnil hM
    exact DialgebraIdeal.mem_toSubalgebra.mpr (h I ((hcoatom_iff I).mpr hM))

end TPNormalizer

end NormalizerAndNilAll

/-! ### 2. Peirce Decompositions and Maximal-Ideal Subalgebras (Theorem 4.11, Remark 4.12, Cor 4.13)
-/

section PeirceAndAllCor

variable {K P : Type*} [Field K] [NeZero (2 : K)] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

omit [Field K] [NeZero (2 : K)] in
/-- For an idempotent `e` of `(P, ·)`, `y ∈ (1 - e) · P` iff `e * y = 0`. -/
theorem mem_oneSubIdempotentMul_iff_mul_eq_zero {R Q : Type*} [CommRing R] [NonUnitalCommRing Q]
    [Module R Q] [IsScalarTower R Q Q] [SMulCommClass R Q Q] {e : Q} (he : IsIdempotentElem e)
    {y : Q} :
    y ∈ oneSubIdempotentMul R e ↔ e * y = 0 := by
  rw [mem_oneSubIdempotentMul]
  constructor
  · rintro ⟨x, rfl⟩
    rw [mul_sub, ← mul_assoc, he.eq, sub_self]
  · intro h0
    exact ⟨y, by rw [h0, sub_zero]⟩

/-- For an idempotent `e`, `(1 - e) · P` is a dialgebra subalgebra of `(P, ·, B)`. -/
def oneSubIdempotentSubalgebra {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    {e : P} (he : IsIdempotentElem e) :
    DialgebraSubalgebra (LinearMap.mul K P) B where
  toSubmodule := oneSubIdempotentMul K e
  mul_mem' {u v} hu hv := by
    change u ∈ oneSubIdempotentMul K e at hu
    change v ∈ oneSubIdempotentMul K e at hv
    change u * v ∈ oneSubIdempotentMul K e
    rw [mem_oneSubIdempotentMul_iff_mul_eq_zero he] at hu hv ⊢
    rw [← mul_assoc, hu, zero_mul]
  br_mem' {u v} hu hv := by
    change u ∈ oneSubIdempotentMul K e at hu
    change v ∈ oneSubIdempotentMul K e at hv
    change B u v ∈ oneSubIdempotentMul K e
    rw [mem_oneSubIdempotentMul_iff_mul_eq_zero he] at hu hv ⊢
    rw [idempotent_mul_br hB he u v, hu, hv, map_zero]

/-- Underlying submodule of `oneSubIdempotentSubalgebra` is `oneSubIdempotentMul K e`. -/
@[simp]
theorem toSubmodule_oneSubIdempotentSubalgebra {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) {e : P} (he : IsIdempotentElem e) :
    (oneSubIdempotentSubalgebra hB he).toSubmodule = oneSubIdempotentMul K e :=
  rfl

/-- Orthogonal direct sum subalgebra `(K ∙ e) + (1 - e) · P` for an idempotent `e`. -/
def idempotentPeirceSubalgebra {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    {e : P} (he : IsIdempotentElem e) :
    DialgebraSubalgebra (LinearMap.mul K P) B where
  toSubmodule := (K ∙ e) ⊔ oneSubIdempotentMul K e
  mul_mem' {x y} hx hy := by
    rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu₁ with ⟨a₁, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu₂ with ⟨a₂, rfl⟩
    have hv₁0 : e * v₁ = 0 := (mem_oneSubIdempotentMul_iff_mul_eq_zero he).mp hv₁
    have hv₂0 : e * v₂ = 0 := (mem_oneSubIdempotentMul_iff_mul_eq_zero he).mp hv₂
    change (a₁ • e + v₁) * (a₂ • e + v₂) ∈ _
    have hexp : (a₁ • e + v₁) * (a₂ • e + v₂) = (a₁ * a₂) • e + v₁ * v₂ := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, he.eq,
        smul_mul_assoc, hv₂0, smul_zero, mul_smul_comm, mul_comm v₁ e, hv₁0, smul_zero,
        add_zero, zero_add]
    rw [hexp]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨a₁ * a₂, rfl⟩)
      ((oneSubIdempotentSubalgebra hB he).mul_mem hv₁ hv₂)
  br_mem' {x y} hx hy := by
    rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu₁ with ⟨a₁, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu₂ with ⟨a₂, rfl⟩
    have hv₁0 : e * v₁ = 0 := (mem_oneSubIdempotentMul_iff_mul_eq_zero he).mp hv₁
    have hv₂0 : e * v₂ = 0 := (mem_oneSubIdempotentMul_iff_mul_eq_zero he).mp hv₂
    have hbev₂ : B e v₂ = 0 := by
      have hcor := LinearMap.congr_fun (leftBrOp_comp_leftMulOp_idempotent hB he) v₂
      simp only [LinearMap.comp_apply, leftBrOp_apply, leftMulOp_apply, hv₂0, map_zero] at hcor
      exact hcor.symm
    have hbv₁e : B v₁ e = 0 := by
      rw [hB.skew]
      have hcor := LinearMap.congr_fun (leftBrOp_comp_leftMulOp_idempotent hB he) v₁
      simp only [LinearMap.comp_apply, leftBrOp_apply, leftMulOp_apply, hv₁0, map_zero] at hcor
      rw [← hcor, neg_zero]
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      map_smul, map_smul, LinearMap.smul_apply, hB.apply_self e, smul_zero, smul_zero,
      LinearMap.smul_apply, hbev₂, smul_zero, map_smul, hbv₁e, smul_zero,
      zero_add, zero_add, zero_add]
    exact Submodule.mem_sup_right ((oneSubIdempotentSubalgebra hB he).br_mem hv₁ hv₂)

omit [NeZero (2 : K)] in
/-- One-dimensional subalgebra `K ∙ e` spanned by an idempotent `e` of `(P, ·)`. -/
def idempotentSpanSubalgebra {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    {e : P} (he : IsIdempotentElem e) : DialgebraSubalgebra (LinearMap.mul K P) B :=
  spanSingletonSubalgebra hB e (by
    rw [he.eq]
    exact Submodule.mem_span_singleton_self e)

omit [NeZero (2 : K)] in
/-- Underlying submodule of `idempotentSpanSubalgebra` is `K ∙ e`. -/
@[simp]
theorem toSubmodule_idempotentSpanSubalgebra {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) {e : P} (he : IsIdempotentElem e) :
    (idempotentSpanSubalgebra hB he).toSubmodule = K ∙ e :=
  rfl

/-- If all maximal subalgebras of a finite-dimensional transposed Poisson algebra `P` are ideals,
then for every idempotent `e` of `P_A`, `P = (K ∙ e) ⊕ (1 - e) · P` as an internal direct sum of
algebras. -/
theorem isInternalAlgebraDirectSum_idempotent_of_coatom_ideal [FiniteDimensional K P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hall : ∀ M : DialgebraSubalgebra (LinearMap.mul K P) B, IsCoatom M →
      ∃ I : DialgebraIdeal (LinearMap.mul K P) B, I.toSubalgebra = M)
    {e : P} (he : IsIdempotentElem e) :
    IsInternalAlgebraDirectSum (LinearMap.mul K P) B
      (idempotentSpanSubalgebra hB he)
      (oneSubIdempotentSubalgebra hB he) := by
  let Ke := idempotentSpanSubalgebra hB he
  let W := oneSubIdempotentSubalgebra hB he
  let A := idempotentPeirceSubalgebra hB he
  have hA_top : A = ⊤ := by
    by_contra hne
    obtain ⟨M, hM_coatom, hAM⟩ := exists_coatom_ge_of_lt_top (lt_top_iff_ne_top.mpr hne)
    obtain ⟨I, hIM⟩ := hall M hM_coatom
    apply hM_coatom.1
    ext x
    simp only [DialgebraSubalgebra.mem_top, iff_true]
    have heM : e ∈ I := by
      have : e ∈ M := hAM (Submodule.mem_sup_left (Submodule.mem_span_singleton_self e))
      rwa [← hIM] at this
    have hex_I : e * x ∈ M := by
      rw [← hIM]
      exact DialgebraIdeal.mem_toSubalgebra.mpr (I.mul_mem_right x heM)
    have hsub_M : x - e * x ∈ M :=
      hAM (Submodule.mem_sup_right (mem_oneSubIdempotentMul.mpr ⟨x, rfl⟩))
    have heq : x = e * x + (x - e * x) := by abel
    rw [heq]
    exact M.add_mem hex_I hsub_M
  have hsup_top : Ke.toSubmodule ⊔ W.toSubmodule = ⊤ := by
    have := congr_arg DialgebraSubalgebra.toSubmodule hA_top
    simpa [A, Ke, W, idempotentPeirceSubalgebra] using this
  have hinf_bot : Ke.toSubmodule ⊓ W.toSubmodule = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hzKe, hzW⟩
    rcases Submodule.mem_span_singleton.mp hzKe with ⟨c, rfl⟩
    have h0 := (mem_oneSubIdempotentMul_iff_mul_eq_zero he).mp hzW
    rw [mul_smul_comm, he.eq] at h0
    rw [Submodule.mem_bot]
    exact h0
  have hmul_lr : bilinSpan (LinearMap.mul K P) Ke.toSubmodule W.toSubmodule = ⊥ := by
    rw [bilinSpan_eq_bot_iff]
    intro u hu v hv
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have hv0 := (mem_oneSubIdempotentMul_iff_mul_eq_zero he).mp hv
    change (c • e) * v = 0
    rw [smul_mul_assoc, hv0, smul_zero]
  have hmul_rl : bilinSpan (LinearMap.mul K P) W.toSubmodule Ke.toSubmodule = ⊥ := by
    rw [bilinSpan_comm_of_symm (fun x y ↦ mul_comm x y)]
    exact hmul_lr
  have hbr_lr : bilinSpan B Ke.toSubmodule W.toSubmodule = ⊥ := by
    rw [bilinSpan_eq_bot_iff]
    intro u hu v hv
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have hv0 := (mem_oneSubIdempotentMul_iff_mul_eq_zero he).mp hv
    have hcor := LinearMap.congr_fun (leftBrOp_comp_leftMulOp_idempotent hB he) v
    simp only [LinearMap.comp_apply, leftBrOp_apply, leftMulOp_apply, hv0, map_zero] at hcor
    rw [map_smul, LinearMap.smul_apply, ← hcor, smul_zero]
  have hbr_rl : bilinSpan B W.toSubmodule Ke.toSubmodule = ⊥ := by
    rw [bilinSpan_comm_of_skew hB.skew]
    exact hbr_lr
  rw [isInternalAlgebraDirectSum_iff]
  exact ⟨IsCompl.of_eq hinf_bot hsup_top, hmul_lr, hmul_rl, hbr_lr, hbr_rl⟩

/-- **Theorem 4.11 (`\label{allthm1}`, `Jin_Hong_4_27__arxiv.tex:L862-864`)**: in a
finite-dimensional transposed Poisson algebra `(P, ·, B)` whose maximal subalgebras are all ideals,
either `P_A` is associative nilpotent or `P = K ∙ e ⊕ (1 - e) · P` as an internal direct sum of
algebras for a nonzero idempotent `e` of `P_A`. -/
theorem isAssocNilpotent_or_idempotent_decomp_of_coatom_ideal [FiniteDimensional K P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hall : ∀ M : DialgebraSubalgebra (LinearMap.mul K P) B, IsCoatom M →
      ∃ I : DialgebraIdeal (LinearMap.mul K P) B, I.toSubalgebra = M) :
    IsAssocNilpotent K (⊤ : Submodule K P) ∨
      ∃ (e : P) (he : IsIdempotentElem e), e ≠ 0 ∧
        IsInternalAlgebraDirectSum (LinearMap.mul K P) B
          (idempotentSpanSubalgebra hB he)
          (oneSubIdempotentSubalgebra hB he) := by
  by_cases hA : IsAssocNilpotent K (⊤ : Submodule K P)
  · exact Or.inl hA
  · obtain ⟨e, he, hne⟩ := exists_nonzero_idempotent_of_not_isAssocNilpotent hA
    exact Or.inr ⟨e, he, hne, isInternalAlgebraDirectSum_idempotent_of_coatom_ideal hB hall he⟩

/-- In any internal direct sum of dialgebras `P = U ⊕ V`, the right summand `V` is an ideal of `P`.
-/
def rightIdealOfInternalDirectSum {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    {M B : Q →ₗ[R] Q →ₗ[R] Q} {U V : DialgebraSubalgebra M B}
    (hd : IsInternalAlgebraDirectSum M B U V) :
    DialgebraIdeal M B where
  toSubmodule := V.toSubmodule
  mul_mem_left' p {v} hv := by
    rcases isInternalAlgebraDirectSum_iff.mp hd with ⟨hcompl, hM1, _, _, _⟩
    have hp : p ∈ U.toSubmodule ⊔ V.toSubmodule := hcompl.sup_eq_top ▸ trivial
    rcases Submodule.mem_sup.mp hp with ⟨u, hu, w, hw, rfl⟩
    rw [map_add, LinearMap.add_apply, (bilinSpan_eq_bot_iff.mp hM1) u hu v hv, zero_add]
    exact V.mul_mem hw hv
  mul_mem_right' {v} p hv := by
    rcases isInternalAlgebraDirectSum_iff.mp hd with ⟨hcompl, _, hM2, _, _⟩
    have hp : p ∈ U.toSubmodule ⊔ V.toSubmodule := hcompl.sup_eq_top ▸ trivial
    rcases Submodule.mem_sup.mp hp with ⟨u, hu, w, hw, rfl⟩
    rw [map_add, (bilinSpan_eq_bot_iff.mp hM2) v hv u hu, zero_add]
    exact V.mul_mem hv hw
  br_mem_left' p {v} hv := by
    rcases isInternalAlgebraDirectSum_iff.mp hd with ⟨hcompl, _, _, hB1, _⟩
    have hp : p ∈ U.toSubmodule ⊔ V.toSubmodule := hcompl.sup_eq_top ▸ trivial
    rcases Submodule.mem_sup.mp hp with ⟨u, hu, w, hw, rfl⟩
    rw [map_add, LinearMap.add_apply, (bilinSpan_eq_bot_iff.mp hB1) u hu v hv, zero_add]
    exact V.br_mem hw hv
  br_mem_right' {v} p hv := by
    rcases isInternalAlgebraDirectSum_iff.mp hd with ⟨hcompl, _, _, _, hB2⟩
    have hp : p ∈ U.toSubmodule ⊔ V.toSubmodule := hcompl.sup_eq_top ▸ trivial
    rcases Submodule.mem_sup.mp hp with ⟨u, hu, w, hw, rfl⟩
    rw [map_add, (bilinSpan_eq_bot_iff.mp hB2) v hv u hu, zero_add]
    exact V.br_mem hv hw

/-- **Remark 4.12 (`\label{allthmremark1}`, `Jin_Hong_4_27__arxiv.tex:L878-880`)**: under the
assumption that every maximal subalgebra of `P` is an ideal, `(1 - e) · P` is an ideal of `P`. -/
def oneSubIdempotentIdeal_of_coatom_ideal [FiniteDimensional K P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hall : ∀ M : DialgebraSubalgebra (LinearMap.mul K P) B, IsCoatom M →
      ∃ I : DialgebraIdeal (LinearMap.mul K P) B, I.toSubalgebra = M)
    {e : P} (he : IsIdempotentElem e) :
    DialgebraIdeal (LinearMap.mul K P) B :=
  rightIdealOfInternalDirectSum (isInternalAlgebraDirectSum_idempotent_of_coatom_ideal hB hall he)

/-- Underlying submodule of `oneSubIdempotentIdeal_of_coatom_ideal` is `oneSubIdempotentMul K e`. -/
@[simp]
theorem toSubmodule_oneSubIdempotentIdeal_of_coatom_ideal [FiniteDimensional K P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hall : ∀ M : DialgebraSubalgebra (LinearMap.mul K P) B, IsCoatom M →
      ∃ I : DialgebraIdeal (LinearMap.mul K P) B, I.toSubalgebra = M)
    {e : P} (he : IsIdempotentElem e) :
    (oneSubIdempotentIdeal_of_coatom_ideal hB hall he).toSubmodule = oneSubIdempotentMul K e :=
  rfl

/-- **Corollary 4.13 (`\label{allcor1}`, `Jin_Hong_4_27__arxiv.tex:L882-884`)**: in a
finite-dimensional Lie-nilpotent transposed Poisson algebra `(P, ·, B)`, all maximal subalgebras of
`P` are ideals iff `P` is nilpotent or `P = (K ∙ e) ⊕ Nil(P)` for a principal idempotent `e`. -/
theorem coatom_is_ideal_iff_nilpotent_or_principal_decomp [FiniteDimensional K P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hLie : IsLieNilpotent B (⊤ : Submodule K P)) :
    (∀ M : DialgebraSubalgebra (LinearMap.mul K P) B, IsCoatom M →
      ∃ I : DialgebraIdeal (LinearMap.mul K P) B, I.toSubalgebra = M) ↔
      (IsDialgebraNilpotent (LinearMap.mul K P) B (⊤ : Submodule K P) ∨
        ∃ (e : P) (he : IsPrincipalIdempotent e),
          IsInternalAlgebraDirectSum (LinearMap.mul K P) B
            (idempotentSpanSubalgebra hB he.1)
            (nilRadical (LinearMap.mul K P) B).toSubalgebra) := by
  constructor
  · intro hall
    by_cases hA : IsAssocNilpotent K (⊤ : Submodule K P)
    · exact Or.inl ((isDialgebraNilpotent_iff_assoc_and_lie hB).mpr ⟨hA, hLie⟩)
    · obtain ⟨e, he_princ⟩ := exists_principal_idempotent_of_not_isAssocNilpotent hA
      have he : IsIdempotentElem e := he_princ.1
      have hd := isInternalAlgebraDirectSum_idempotent_of_coatom_ideal hB hall he
      let W := oneSubIdempotentIdeal_of_coatom_ideal hB hall he
      have hW_assoc : IsAssocNilpotent K W.toSubmodule := by
        by_contra hnot_W
        let WS := W.toSubalgebra
        let eWS : ↥WS ≃ₗ[K] ↥WS.toSubmodule :=
          { toFun := fun x ↦ ⟨x.1, x.2⟩
            invFun := fun x ↦ ⟨x.1, x.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have _ : FiniteDimensional K ↥WS := LinearEquiv.finiteDimensional eWS.symm
        have hnot_sub : ¬ IsAssocNilpotent K (⊤ : Submodule K ↥WS) := by
          rintro ⟨m, hm⟩
          apply hnot_W
          refine isAssocNilpotent_iff.mpr ⟨m, ?_⟩
          have hmap := map_assocLowerCentralSeries_subtype WS m
          rw [hm, Submodule.map_bot] at hmap
          simpa [WS] using hmap.symm
        obtain ⟨u, hu_idem, hu_ne⟩ := exists_nonzero_idempotent_of_not_isAssocNilpotent hnot_sub
        have hu1_idem : IsIdempotentElem u.1 := by
          change u.1 * u.1 = u.1
          have := congr_arg Subtype.val hu_idem.eq
          simpa using this
        have heu : u.1 * e = 0 := by
          rw [mul_comm]
          exact (mem_oneSubIdempotentMul_iff_mul_eq_zero he).mp u.2
        have hu0 : u.1 = 0 := he_princ.2.2 u.1 hu1_idem heu
        exact hu_ne (Subtype.ext hu0)
      have hW_lie : IsLieNilpotent B W.toSubmodule := by
        rcases isLieNilpotent_iff.mp hLie with ⟨s, hs⟩
        exact isLieNilpotent_iff.mpr ⟨s, eq_bot_iff.mpr
          ((lieLowerCentralSeries_mono B (le_top : W.toSubmodule ≤ ⊤) s).trans hs.le)⟩
      have hW_nil : IsDialgebraNilpotent (LinearMap.mul K P) B W.toSubmodule := by
        have hsub := (isDialgebraNilpotent_subalgebra_iff_assoc_and_lie hB W.toSubalgebra).mpr
          ⟨by rwa [DialgebraIdeal.toSubalgebra_toSubmodule],
           by rwa [DialgebraIdeal.toSubalgebra_toSubmodule]⟩
        rwa [DialgebraIdeal.toSubalgebra_toSubmodule] at hsub
      have hW_eq_nil : W = nilRadical (LinearMap.mul K P) B := by
        refine le_antisymm (le_nilRadical_of_isDialgebraNilpotent hW_nil) ?_
        intro z hz
        rcases isInternalAlgebraDirectSum_iff.mp hd with ⟨hcompl, _, _, _, _⟩
        have hz_sup : z ∈ (K ∙ e) ⊔ W.toSubmodule := hcompl.sup_eq_top ▸ trivial
        rcases Submodule.mem_sup.mp hz_sup with ⟨u, hu, w, hw, rfl⟩
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        have hc0 : c = 0 := by
          by_contra hc_ne
          have hce_nil : c • e ∈ nilRadical (LinearMap.mul K P) B := by
            have heq : c • e = (c • e + w) - w := by abel
            rw [heq]
            exact (nilRadical (LinearMap.mul K P) B).sub_mem hz
              (le_nilRadical_of_isDialgebraNilpotent hW_nil hw)
          have he_nil : e ∈ (nilRadical (LinearMap.mul K P) B).toSubmodule := by
            have := (nilRadical (LinearMap.mul K P) B).smul_mem c⁻¹ hce_nil
            rwa [inv_smul_smul₀ hc_ne] at this
          have he_assoc : e ∈ assocNilRadical K P :=
            nilRadical_toSubmodule_le_assocNilRadical B hB he_nil
          rcases mem_assocNilRadical_iff_isNilpotent.mp he_assoc with ⟨m, hm⟩
          have hpow_e : ∀ k : ℕ, (leftMulOp K e ^ k) e = e := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [pow_succ', mul_apply_eq_comp, ihk, leftMulOp_apply, he.eq]
          have he0 : e = 0 := by
            rw [← hpow_e m, hm, LinearMap.zero_apply]
          exact he_princ.2.1 he0
        rw [hc0, zero_smul, zero_add]
        exact hw
      have hsub_eq : oneSubIdempotentSubalgebra hB he =
          (nilRadical (LinearMap.mul K P) B).toSubalgebra := by
        ext x
        rw [← hW_eq_nil]
        rfl
      refine Or.inr ⟨e, he_princ, ?_⟩
      rwa [← hsub_eq]
  · rintro (hnil | ⟨e, he_princ, hd⟩)
    · exact fun M hM ↦ maximal_subalgebra_is_ideal_of_nilpotent hB hnil hM
    · intro M hM
      let N := nilRadical (LinearMap.mul K P) B
      let Ke := idempotentSpanSubalgebra hB he_princ.1
      rcases isInternalAlgebraDirectSum_iff.mp hd with ⟨hcompl, hM1, hM2, hB1, hB2⟩
      have hN_nil : IsDialgebraNilpotent (LinearMap.mul K P) B N.toSubmodule :=
        isDialgebraNilpotent_nilRadical hB
      have hN_assoc : IsAssocNilpotent K N.toSubmodule := by
        have hsub : IsDialgebraNilpotent (LinearMap.mul K P) B N.toSubalgebra.toSubmodule := by
          rwa [DialgebraIdeal.toSubalgebra_toSubmodule]
        exact ((isDialgebraNilpotent_subalgebra_iff_assoc_and_lie hB N.toSubalgebra).mp hsub).1
      rcases isAssocNilpotent_iff.mp hN_assoc with ⟨m_nil, hm_nil⟩
      by_cases heM : e ∈ M
      · let NS := N.toSubalgebra
        let M' := NS.comapSubtype M
        have hM'_lt : M' < ⊤ := by
          refine lt_top_iff_ne_top.mpr fun htop ↦ hM.1 ?_
          ext z
          simp only [DialgebraSubalgebra.mem_top, iff_true]
          have hz_sup : z ∈ (K ∙ e) ⊔ N.toSubmodule := hcompl.sup_eq_top ▸ trivial
          rcases Submodule.mem_sup.mp hz_sup with ⟨u, hu, n, hn, rfl⟩
          rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
          have hnM : n ∈ M := by
            have hmem : (⟨n, hn⟩ : ↥NS) ∈ M' := htop ▸ DialgebraSubalgebra.mem_top _
            exact DialgebraSubalgebra.mem_comapSubtype.mp hmem
          exact M.add_mem (M.smul_mem c heM) hnM
        have hM'_coatom : IsCoatom M' := by
          refine ⟨hM'_lt.ne, fun T' hMT' ↦ ?_⟩
          let T : DialgebraSubalgebra (LinearMap.mul K P) B :=
            { toSubmodule := (K ∙ e) ⊔ (NS.mapSubtype T').toSubmodule
              mul_mem' := fun {x y} hx hy ↦ by
                rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
                rcases Submodule.mem_sup.mp hy with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
                have hv₁N : v₁ ∈ NS := NS.mapSubtype_le T' hv₁
                have hv₂N : v₂ ∈ NS := NS.mapSubtype_le T' hv₂
                change (u₁ + v₁) * (u₂ + v₂) ∈ _
                rw [add_mul, mul_add, mul_add,
                  show u₁ * v₂ = 0 from (bilinSpan_eq_bot_iff.mp hM1) u₁ hu₁ v₂ hv₂N,
                  show v₁ * u₂ = 0 from (bilinSpan_eq_bot_iff.mp hM2) v₁ hv₁N u₂ hu₂,
                  add_zero, zero_add]
                exact Submodule.add_mem_sup (Ke.mul_mem hu₁ hu₂)
                  ((NS.mapSubtype T').mul_mem hv₁ hv₂)
              br_mem' := fun {x y} hx hy ↦ by
                rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
                rcases Submodule.mem_sup.mp hy with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
                have hv₁N : v₁ ∈ NS := NS.mapSubtype_le T' hv₁
                have hv₂N : v₂ ∈ NS := NS.mapSubtype_le T' hv₂
                rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
                  (bilinSpan_eq_bot_iff.mp hB1) u₁ hu₁ v₂ hv₂N,
                  (bilinSpan_eq_bot_iff.mp hB2) v₁ hv₁N u₂ hu₂, add_zero, zero_add]
                exact Submodule.add_mem_sup (Ke.br_mem hu₁ hu₂)
                  ((NS.mapSubtype T').br_mem hv₁ hv₂) }
          have hMT : M < T := by
            refine lt_of_le_of_ne (fun z hz ↦ ?_) fun heq ↦ hMT'.ne ?_
            · have hz_sup : z ∈ (K ∙ e) ⊔ N.toSubmodule := hcompl.sup_eq_top ▸ trivial
              rcases Submodule.mem_sup.mp hz_sup with ⟨u, hu, n, hn, rfl⟩
              rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
              have hnM : n ∈ M := by
                have hsub_eq : n = (c • e + n) - c • e := by abel
                rw [hsub_eq]
                exact M.sub_mem hz (M.smul_mem c heM)
              have hnT' : (⟨n, hn⟩ : ↥NS) ∈ T' :=
                hMT'.le (DialgebraSubalgebra.mem_comapSubtype.mpr hnM)
              exact Submodule.add_mem_sup hu
                (DialgebraSubalgebra.mem_mapSubtype.mpr ⟨hn, hnT'⟩)
            · ext w
              constructor
              · intro hw
                exact hMT'.le hw
              · intro hw
                have hwT : w.1 ∈ T := Submodule.mem_sup_right
                  (DialgebraSubalgebra.mem_mapSubtype.mpr ⟨w.2, hw⟩)
                rw [← heq] at hwT
                exact DialgebraSubalgebra.mem_comapSubtype.mpr hwT
          have hT_top : T = ⊤ := hM.2 T hMT
          ext w
          simp only [DialgebraSubalgebra.mem_top, iff_true]
          have hwT : w.1 ∈ (K ∙ e) ⊔ (NS.mapSubtype T').toSubmodule := by
            change w.1 ∈ T
            rw [hT_top]
            exact DialgebraSubalgebra.mem_top w.1
          rcases Submodule.mem_sup.mp hwT with ⟨u, hu, v, hv, huv⟩
          have hu_zero : u = 0 := by
            have huN : u ∈ N.toSubmodule := by
              have heq_u : u = w.1 - v := eq_sub_of_add_eq huv
              rw [heq_u]
              exact N.sub_mem w.2 (NS.mapSubtype_le T' hv)
            have hmem : u ∈ Ke.toSubmodule ⊓ NS.toSubmodule := ⟨hu, huN⟩
            rw [hcompl.inf_eq_bot] at hmem
            exact (Submodule.mem_bot K).mp hmem
          rw [hu_zero, zero_add] at huv
          rcases DialgebraSubalgebra.mem_mapSubtype.mp hv with ⟨hvN, hvT'⟩
          have hw_eq : w = ⟨v, hvN⟩ := Subtype.ext huv.symm
          rwa [hw_eq]
        have hNS_nil : IsDialgebraNilpotent (LinearMap.mul K ↥NS) NS.restrictBr
            (⊤ : Submodule K ↥NS) := by
          simp only [isDialgebraNilpotent_iff, DialgebraSubalgebra.linearMap_mul_eq_restrictMul]
          rcases isDialgebraNilpotent_iff.mp hN_nil with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hmap : (lowerCentralSeries NS.restrictMul NS.restrictBr ⊤ k).map
              NS.toSubmodule.subtype =
              lowerCentralSeries (LinearMap.mul K P) B N.toSubmodule k :=
            map_lowerCentralSeries_subtype NS k
          rw [hk] at hmap
          rw [eq_bot_iff]
          intro x hx
          have hx0 : (x : P) ∈ (⊥ : Submodule K P) :=
            hmap ▸ Submodule.mem_map_of_mem hx
          rw [Submodule.mem_bot] at hx0 ⊢
          exact Subtype.ext hx0
        have hNS_tp : NS.restrictBr.IsTransposedPoissonBracket :=
          NS.isTransposedPoissonBracket_restrictBr hB
        obtain ⟨I', hI'⟩ := maximal_subalgebra_is_ideal_of_nilpotent hNS_tp hNS_nil hM'_coatom
        refine ⟨mkTPIdeal hB M.toSubmodule
          (fun p x hx ↦ ?_) (fun p x hx ↦ ?_), DialgebraSubalgebra.ext fun _ ↦ Iff.rfl⟩
        · have hp_sup : p ∈ (K ∙ e) ⊔ N.toSubmodule := hcompl.sup_eq_top ▸ trivial
          have hx_sup : x ∈ (K ∙ e) ⊔ N.toSubmodule := hcompl.sup_eq_top ▸ trivial
          rcases Submodule.mem_sup.mp hp_sup with ⟨u₁, hu₁, n₁, hn₁, rfl⟩
          rcases Submodule.mem_sup.mp hx_sup with ⟨u₂, hu₂, n₂, hn₂, rfl⟩
          rcases Submodule.mem_span_singleton.mp hu₁ with ⟨a₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hu₂ with ⟨a₂, rfl⟩
          have hn₂M : n₂ ∈ M := by
            have heq_n₂ : n₂ = (a₂ • e + n₂) - a₂ • e := by abel
            rw [heq_n₂]
            exact M.sub_mem hx (M.smul_mem a₂ heM)
          have hn₂I' : (⟨n₂, hn₂⟩ : ↥NS) ∈ I' := by
            rw [← DialgebraIdeal.mem_toSubalgebra, hI']
            exact DialgebraSubalgebra.mem_comapSubtype.mpr hn₂M
          have hn₁n₂_M : n₁ * n₂ ∈ M := by
            have hmem := I'.mul_mem_left ⟨n₁, hn₁⟩ hn₂I'
            have hM' : (⟨n₁ * n₂, N.mul_mem_left n₁ hn₂⟩ : ↥NS) ∈ M' :=
              hI' ▸ DialgebraIdeal.mem_toSubalgebra.mpr hmem
            exact DialgebraSubalgebra.mem_comapSubtype.mp hM'
          have hexp : (a₁ • e + n₁) * (a₂ • e + n₂) = (a₁ * a₂) • e + n₁ * n₂ := by
            have h01 : (a₁ • e) * n₂ = 0 := (bilinSpan_eq_bot_iff.mp hM1) (a₁ • e) hu₁ n₂ hn₂
            have h02 : n₁ * (a₂ • e) = 0 := (bilinSpan_eq_bot_iff.mp hM2) n₁ hn₁ (a₂ • e) hu₂
            rw [add_mul, mul_add, mul_add, h01, h02, add_zero, zero_add,
              smul_mul_assoc, mul_smul_comm, smul_smul, he_princ.1.eq]
          rw [hexp]
          exact M.add_mem (M.smul_mem (a₁ * a₂) heM) hn₁n₂_M
        · have hp_sup : p ∈ (K ∙ e) ⊔ N.toSubmodule := hcompl.sup_eq_top ▸ trivial
          have hx_sup : x ∈ (K ∙ e) ⊔ N.toSubmodule := hcompl.sup_eq_top ▸ trivial
          rcases Submodule.mem_sup.mp hp_sup with ⟨u₁, hu₁, n₁, hn₁, rfl⟩
          rcases Submodule.mem_sup.mp hx_sup with ⟨u₂, hu₂, n₂, hn₂, rfl⟩
          rcases Submodule.mem_span_singleton.mp hu₂ with ⟨a₂, rfl⟩
          have hn₂M : n₂ ∈ M := by
            have heq_n₂ : n₂ = (a₂ • e + n₂) - a₂ • e := by abel
            rw [heq_n₂]
            exact M.sub_mem hx (M.smul_mem a₂ heM)
          have hn₂I' : (⟨n₂, hn₂⟩ : ↥NS) ∈ I' := by
            rw [← DialgebraIdeal.mem_toSubalgebra, hI']
            exact DialgebraSubalgebra.mem_comapSubtype.mpr hn₂M
          have hbn₁n₂_M : B n₁ n₂ ∈ M := by
            have hmem := I'.br_mem_left ⟨n₁, hn₁⟩ hn₂I'
            have hM' : (⟨B n₁ n₂, N.br_mem_left n₁ hn₂⟩ : ↥NS) ∈ M' :=
              hI' ▸ DialgebraIdeal.mem_toSubalgebra.mpr hmem
            exact DialgebraSubalgebra.mem_comapSubtype.mp hM'
          have hu₁u₂ : B u₁ (a₂ • e) = 0 := by
            rcases Submodule.mem_span_singleton.mp hu₁ with ⟨a₁, rfl⟩
            rw [map_smul, map_smul, LinearMap.smul_apply, hB.apply_self e, smul_zero, smul_zero]
          rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hu₁u₂,
            (bilinSpan_eq_bot_iff.mp hB1) u₁ hu₁ n₂ hn₂,
            (bilinSpan_eq_bot_iff.mp hB2) n₁ hn₁ (a₂ • e) hu₂,
            zero_add, zero_add, zero_add]
          exact hbn₁n₂_M
      · refine ⟨N, ?_⟩
        have hM_le_N : M ≤ N.toSubalgebra := by
          intro z hz
          have hz_sup : z ∈ (K ∙ e) ⊔ N.toSubmodule := hcompl.sup_eq_top ▸ trivial
          rcases Submodule.mem_sup.mp hz_sup with ⟨u, hu, n, hn, rfl⟩
          rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
          by_cases hc : c = 0
          · rw [hc, zero_smul, zero_add]
            exact DialgebraIdeal.mem_toSubalgebra.mpr hn
          · exfalso
            let n' : P := c⁻¹ • n
            have hn' : n' ∈ N.toSubmodule := N.smul_mem c⁻¹ hn
            let y : P := e + n'
            have hyM : y ∈ M := by
              have hy_eq : y = c⁻¹ • (c • e + n) := by
                dsimp [y, n']
                rw [smul_add, inv_smul_smul₀ hc]
              rw [hy_eq]
              exact M.smul_mem c⁻¹ hz
            let pseq : ℕ → P := Nat.rec y fun _ pk ↦ y * pk
            have hpseq_M : ∀ k : ℕ, pseq k ∈ M := by
              intro k
              induction k with
              | zero => exact hyM
              | succ k ihk => exact M.mul_mem hyM ihk
            have hpseq_form : ∀ k : ℕ, ∃ w ∈ assocLowerCentralSeries K N.toSubmodule k,
                pseq k = e + w := by
              intro k
              induction k with
              | zero => exact ⟨n', by simpa using hn', rfl⟩
              | succ k ihk =>
                rcases ihk with ⟨w, hw, hpk⟩
                have hwN : w ∈ N.toSubmodule :=
                  assocLowerCentralSeries_antitone (fun _ hx _ hy ↦ N.mul_mem_right _ hx)
                    (Nat.zero_le k) hw
                refine ⟨n' * w, ?_, ?_⟩
                · rw [assocLowerCentralSeries_succ]
                  exact apply_mem_bilinSpan hn' hw
                · change (e + n') * pseq k = e + n' * w
                  have h01 : e * w = 0 :=
                    (bilinSpan_eq_bot_iff.mp hM1) e (Submodule.mem_span_singleton_self e) w hwN
                  have h02 : n' * e = 0 :=
                    (bilinSpan_eq_bot_iff.mp hM2) n' hn' e (Submodule.mem_span_singleton_self e)
                  rw [hpk, add_mul, mul_add, mul_add, he_princ.1.eq, h01, h02, add_zero, zero_add]
            rcases hpseq_form m_nil with ⟨w, hw, hpm⟩
            rw [hm_nil] at hw
            rw [(Submodule.mem_bot K).mp hw, add_zero] at hpm
            exact heM (hpm ▸ hpseq_M m_nil)
        have hN_ne_top : N.toSubalgebra ≠ ⊤ := by
          intro htop
          have heN : e ∈ N.toSubmodule := by
            have : e ∈ N.toSubalgebra := htop ▸ DialgebraSubalgebra.mem_top e
            exact DialgebraIdeal.mem_toSubalgebra.mp this
          have hmem : e ∈ (idempotentSpanSubalgebra hB he_princ.1).toSubmodule ⊓
              N.toSubalgebra.toSubmodule :=
            ⟨Submodule.mem_span_singleton_self e, heN⟩
          rw [hcompl.inf_eq_bot] at hmem
          exact he_princ.2.1 ((Submodule.mem_bot K).mp hmem)
        by_contra hne
        exact hN_ne_top (hM.2 N.toSubalgebra (lt_of_le_of_ne hM_le_N (Ne.symm hne)))

end PeirceAndAllCor

/-! ### 3. `F(P) = P^1`, Nilpotent Bounds, Frattini Series, and Theorem 4.21 -/

section FrattiniDerivedAndSeries

variable {K P : Type*} [Field K] [NeZero (2 : K)] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

/-- **Theorem 4.15 (`\label{nilFP}`, `Jin_Hong_4_27__arxiv.tex:L906-908`)**: in any nilpotent
transposed Poisson algebra `(P, ·, B)`, `F(P) = P^1`. -/
theorem frattiniSubalgebra_eq_derived_of_nilpotent {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket)
    (hnil : IsDialgebraNilpotent (LinearMap.mul K P) B (⊤ : Submodule K P)) :
    (frattiniSubalgebra (LinearMap.mul K P) B).toSubmodule =
      lowerCentralSeries (LinearMap.mul K P) B ⊤ 1 := by
  classical
  refine le_antisymm (frattiniSubalgebra_le_derived (LinearMap.mul K P) B) ?_
  intro x hx
  rw [DialgebraSubalgebra.mem_toSubmodule, mem_frattiniSubalgebra]
  intro M hM
  obtain ⟨I, hIM⟩ := maximal_subalgebra_is_ideal_of_nilpotent hB hnil hM
  have hex : ∃ m : ℕ, lowerCentralSeries (LinearMap.mul K P) B ⊤ m ≤ M.toSubmodule := by
    rcases isDialgebraNilpotent_iff.mp hnil with ⟨m, hm⟩
    exact ⟨m, hm.le.trans bot_le⟩
  let k := Nat.find hex
  have hk_spec : lowerCentralSeries (LinearMap.mul K P) B ⊤ k ≤ M.toSubmodule := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hkeq, lowerCentralSeries_zero] at hk_spec
    exact hM.1 (DialgebraSubalgebra.toSubmodule_injective
      ((top_le_iff.mp hk_spec).trans DialgebraSubalgebra.toSubmodule_top.symm))
  let n := k - 1
  have hn_succ : n + 1 = k := Nat.sub_add_cancel hk_pos
  have hn_not : ¬ lowerCentralSeries (LinearMap.mul K P) B ⊤ n ≤ M.toSubmodule :=
    Nat.find_min hex (Nat.sub_lt hk_pos Nat.zero_lt_one)
  let Pn := lowerCentralSeriesIdeal hB ⊤ n
  have hPnM_top : Pn.toSubalgebra ⊔ M = ⊤ := by
    refine hM.2 (Pn.toSubalgebra ⊔ M) ?_
    refine lt_of_le_of_ne le_sup_right fun heq ↦ hn_not ?_
    have hle : Pn.toSubalgebra ≤ M := le_sup_left.trans heq.symm.le
    intro z hz
    have hzPn : z ∈ Pn.toSubalgebra := by
      rw [DialgebraIdeal.mem_toSubalgebra, ← DialgebraIdeal.mem_toSubmodule,
        toSubmodule_lowerCentralSeriesIdeal, DialgebraIdeal.toSubmodule_top]
      exact hz
    exact hle hzPn
  have hPnM_sub : lowerCentralSeries (LinearMap.mul K P) B ⊤ n ⊔ M.toSubmodule = ⊤ := by
    have := congr_arg DialgebraSubalgebra.toSubmodule hPnM_top
    simpa [Pn, DialgebraIdeal.toSubmodule_toSubalgebra_sup] using this
  have hsucc_eq := lowerCentralSeries_succ_eq hB (⊤ : DialgebraSubalgebra (LinearMap.mul K P) B) n
  rw [DialgebraSubalgebra.toSubmodule_top, hn_succ] at hsucc_eq
  have hP1_le_M : lowerCentralSeries (LinearMap.mul K P) B ⊤ 1 ≤ M.toSubmodule := by
    rw [lowerCentralSeries_one]
    refine sup_le ?_ ?_
    · rw [bilinSpan_le_iff]
      intro u _ v _
      have hu : u ∈ lowerCentralSeries (LinearMap.mul K P) B ⊤ n ⊔ M.toSubmodule :=
        (eq_top_iff.mp hPnM_sub) trivial
      have hv : v ∈ lowerCentralSeries (LinearMap.mul K P) B ⊤ n ⊔ M.toSubmodule :=
        (eq_top_iff.mp hPnM_sub) trivial
      rcases Submodule.mem_sup.mp hu with ⟨p₁, hp₁, m₁, hm₁, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨p₂, hp₂, m₂, hm₂, rfl⟩
      change (p₁ + m₁) * (p₂ + m₂) ∈ M.toSubmodule
      rw [add_mul, mul_add, mul_add]
      have hp1p2 : p₁ * p₂ ∈ M.toSubmodule := by
        refine hk_spec ?_
        rw [hsucc_eq]
        exact Submodule.mem_sup_left (apply_mem_bilinSpan trivial hp₂)
      have hm1_I : m₁ ∈ I := DialgebraIdeal.mem_toSubalgebra.mp (hIM ▸ hm₁)
      have hm2_I : m₂ ∈ I := DialgebraIdeal.mem_toSubalgebra.mp (hIM ▸ hm₂)
      have hrest : p₁ * m₂ + (m₁ * p₂ + m₁ * m₂) ∈ M.toSubmodule := by
        rw [← hIM]
        exact I.add_mem (I.mul_mem_left p₁ hm2_I)
          (I.add_mem (I.mul_mem_right p₂ hm1_I) (I.mul_mem_left m₁ hm2_I))
      have hrearr : p₁ * p₂ + p₁ * m₂ + (m₁ * p₂ + m₁ * m₂) =
          p₁ * p₂ + (p₁ * m₂ + (m₁ * p₂ + m₁ * m₂)) := by abel
      rw [hrearr]
      exact M.add_mem hp1p2 hrest
    · rw [bilinSpan_le_iff]
      intro u _ v _
      have hu : u ∈ lowerCentralSeries (LinearMap.mul K P) B ⊤ n ⊔ M.toSubmodule :=
        (eq_top_iff.mp hPnM_sub) trivial
      have hv : v ∈ lowerCentralSeries (LinearMap.mul K P) B ⊤ n ⊔ M.toSubmodule :=
        (eq_top_iff.mp hPnM_sub) trivial
      rcases Submodule.mem_sup.mp hu with ⟨p₁, hp₁, m₁, hm₁, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨p₂, hp₂, m₂, hm₂, rfl⟩
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
      have hbp1p2 : B p₁ p₂ ∈ M.toSubmodule := by
        refine hk_spec ?_
        rw [hsucc_eq]
        exact Submodule.mem_sup_right (apply_mem_bilinSpan trivial hp₂)
      have hm1_I : m₁ ∈ I := DialgebraIdeal.mem_toSubalgebra.mp (hIM ▸ hm₁)
      have hm2_I : m₂ ∈ I := DialgebraIdeal.mem_toSubalgebra.mp (hIM ▸ hm₂)
      have hrest : B p₁ m₂ + (B m₁ p₂ + B m₁ m₂) ∈ M.toSubmodule := by
        rw [← hIM]
        exact I.add_mem (I.br_mem_left p₁ hm2_I)
          (I.add_mem (I.br_mem_right p₂ hm1_I) (I.br_mem_left m₁ hm2_I))
      have hrearr : B p₁ p₂ + B m₁ p₂ + (B p₁ m₂ + B m₁ m₂) =
          B p₁ p₂ + (B p₁ m₂ + (B m₁ p₂ + B m₁ m₂)) := by abel
      rw [hrearr]
      exact M.add_mem hbp1p2 hrest
  exact hP1_le_M hx

/-- **Corollary 4.18 (`\label{F(P)lower bounds-Nil}`, `Jin_Hong_4_27__arxiv.tex:L934-936`,
part 1)**: in a finite-dimensional transposed Poisson algebra `(P, ·, B)` with `N = Nil(P)`,
`N^1 ⊆ N ∩ F(P)`. -/
theorem derived_nilRadical_le_inf_frattiniSubalgebra [FiniteDimensional K P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket) :
    lowerCentralSeries (LinearMap.mul K P) B
        (nilRadical (LinearMap.mul K P) B).toSubmodule 1 ≤
      (nilRadical (LinearMap.mul K P) B).toSubmodule ⊓
        (frattiniSubalgebra (LinearMap.mul K P) B).toSubmodule := by
  let N := nilRadical (LinearMap.mul K P) B
  let NS := N.toSubalgebra
  have hN_nil : IsDialgebraNilpotent (LinearMap.mul K P) B N.toSubmodule :=
    isDialgebraNilpotent_nilRadical hB
  have hNS_nil : IsDialgebraNilpotent (LinearMap.mul K ↥NS) NS.restrictBr
      (⊤ : Submodule K ↥NS) := by
    simp only [isDialgebraNilpotent_iff, DialgebraSubalgebra.linearMap_mul_eq_restrictMul]
    rcases isDialgebraNilpotent_iff.mp hN_nil with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmap : (lowerCentralSeries NS.restrictMul NS.restrictBr ⊤ k).map
        NS.toSubmodule.subtype =
        lowerCentralSeries (LinearMap.mul K P) B N.toSubmodule k :=
      map_lowerCentralSeries_subtype NS k
    rw [hk] at hmap
    rw [eq_bot_iff]
    intro x hx
    have hx0 : (x : P) ∈ (⊥ : Submodule K P) := hmap ▸ Submodule.mem_map_of_mem hx
    rw [Submodule.mem_bot] at hx0 ⊢
    exact Subtype.ext hx0
  have hNS_tp : NS.restrictBr.IsTransposedPoissonBracket :=
    NS.isTransposedPoissonBracket_restrictBr hB
  have hFN_eq := frattiniSubalgebra_eq_derived_of_nilpotent hNS_tp hNS_nil
  let N1 := lowerCentralSeriesIdeal hB N 1
  have hN1_le_FN : N1.toSubalgebra ≤
      NS.mapSubtype (frattiniSubalgebra NS.restrictMul NS.restrictBr) := by
    intro x hx
    have hxN1 : x ∈ lowerCentralSeries (LinearMap.mul K P) B N.toSubmodule 1 := by
      have : x ∈ N1.toSubmodule := hx
      rwa [toSubmodule_lowerCentralSeriesIdeal] at this
    rw [← DialgebraIdeal.toSubalgebra_toSubmodule, ← map_lowerCentralSeries_subtype NS 1] at hxN1
    rcases Submodule.mem_map.mp hxN1 with ⟨u, hu, rfl⟩
    rw [← DialgebraSubalgebra.linearMap_mul_eq_restrictMul, ← hFN_eq] at hu
    exact DialgebraSubalgebra.mem_mapSubtype.mpr ⟨u.2, hu⟩
  have hN1_le_FP : N1.toSubalgebra ≤ frattiniSubalgebra (LinearMap.mul K P) B :=
    le_frattiniSubalgebra_of_ideal_le_subalgebra_frattini hN1_le_FN
  refine le_inf (lowerCentralSeries_le_self NS 1) ?_
  intro x hx
  have hx' : x ∈ N1.toSubalgebra := by
    rw [DialgebraIdeal.mem_toSubalgebra, ← DialgebraIdeal.mem_toSubmodule,
      toSubmodule_lowerCentralSeriesIdeal]
    exact hx
  exact hN1_le_FP hx'

/-- **Corollary 4.18 (`\label{F(P)lower bounds-Nil}`, `Jin_Hong_4_27__arxiv.tex:L934-936`,
part 2)**: in a finite-dimensional transposed Poisson algebra `(P, ·, B)` with `N = Nil(P)`,
`N ∩ F(P) ⊆ φ(P)`. -/
theorem nilRadical_inf_frattiniSubalgebra_le_frattiniIdeal [FiniteDimensional K P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket) :
    (nilRadical (LinearMap.mul K P) B).toSubmodule ⊓
        (frattiniSubalgebra (LinearMap.mul K P) B).toSubmodule ≤
      (frattiniIdeal (LinearMap.mul K P) B).toSubmodule := by
  let N := nilRadical (LinearMap.mul K P) B
  let FP := frattiniSubalgebra (LinearMap.mul K P) B
  let Ksub := N.toSubmodule ⊓ FP.toSubmodule
  have hN1_le : lowerCentralSeries (LinearMap.mul K P) B N.toSubmodule 1 ≤ Ksub :=
    derived_nilRadical_le_inf_frattiniSubalgebra hB
  let KId : DialgebraIdeal (LinearMap.mul K P) B :=
    mkTPIdeal hB Ksub
      (fun p k hk ↦ by
        refine ⟨N.mul_mem_left p hk.1, ?_⟩
        change p * k ∈ FP
        rw [mem_frattiniSubalgebra]
        intro M hM
        by_cases hNM : N.toSubalgebra ≤ M
        · exact hNM (DialgebraIdeal.mem_toSubalgebra.mpr (N.mul_mem_left p hk.1))
        · have hsup : N.toSubalgebra ⊔ M = ⊤ :=
            hM.2 _ (lt_of_le_of_ne le_sup_right fun heq ↦ hNM (le_sup_left.trans heq.symm.le))
          have hsub : N.toSubmodule ⊔ M.toSubmodule = ⊤ := by
            have := congr_arg DialgebraSubalgebra.toSubmodule hsup
            simpa [DialgebraIdeal.toSubmodule_toSubalgebra_sup] using this
          have hp : p ∈ N.toSubmodule ⊔ M.toSubmodule := hsub ▸ trivial
          rcases Submodule.mem_sup.mp hp with ⟨n, hn, m, hm, rfl⟩
          rw [add_mul]
          have hnk : n * k ∈ M := by
            have hmem : n * k ∈ lowerCentralSeries (LinearMap.mul K P) B N.toSubmodule 1 := by
              rw [lowerCentralSeries_one]
              exact Submodule.mem_sup_left (apply_mem_bilinSpan hn hk.1)
            exact (mem_frattiniSubalgebra.mp (hN1_le hmem).2) M hM
          have hmk : m * k ∈ M := M.mul_mem hm ((mem_frattiniSubalgebra.mp hk.2) M hM)
          exact M.add_mem hnk hmk)
      (fun p k hk ↦ by
        refine ⟨N.br_mem_left p hk.1, ?_⟩
        change B p k ∈ FP
        rw [mem_frattiniSubalgebra]
        intro M hM
        by_cases hNM : N.toSubalgebra ≤ M
        · exact hNM (DialgebraIdeal.mem_toSubalgebra.mpr (N.br_mem_left p hk.1))
        · have hsup : N.toSubalgebra ⊔ M = ⊤ :=
            hM.2 _ (lt_of_le_of_ne le_sup_right fun heq ↦ hNM (le_sup_left.trans heq.symm.le))
          have hsub : N.toSubmodule ⊔ M.toSubmodule = ⊤ := by
            have := congr_arg DialgebraSubalgebra.toSubmodule hsup
            simpa [DialgebraIdeal.toSubmodule_toSubalgebra_sup] using this
          have hp : p ∈ N.toSubmodule ⊔ M.toSubmodule := hsub ▸ trivial
          rcases Submodule.mem_sup.mp hp with ⟨n, hn, m, hm, rfl⟩
          rw [map_add, LinearMap.add_apply]
          have hbnk : B n k ∈ M := by
            have hmem : B n k ∈ lowerCentralSeries (LinearMap.mul K P) B N.toSubmodule 1 := by
              rw [lowerCentralSeries_one]
              exact Submodule.mem_sup_right (apply_mem_bilinSpan hn hk.1)
            exact (mem_frattiniSubalgebra.mp (hN1_le hmem).2) M hM
          have hbmk : B m k ∈ M := M.br_mem hm ((mem_frattiniSubalgebra.mp hk.2) M hM)
          exact M.add_mem hbnk hbmk)
  have hle : KId ≤ frattiniIdeal (LinearMap.mul K P) B :=
    le_frattiniIdeal_of_le_frattiniSubalgebra fun _ hx ↦ hx.2
  exact hle

/-- In any finite-dimensional dialgebra `(P, M, B)` over a field `K`, the Frattini series vanishes
by step `finrank K P`, so `frattiniIndex M B ≤ finrank K P` (`Jin_Hong_4_27__arxiv.tex:L951`). -/
theorem frattiniIndex_le_finrank {R Q : Type*} [Field R] [AddCommGroup Q] [Module R Q]
    [FiniteDimensional R Q] (M B : Q →ₗ[R] Q →ₗ[R] Q) :
    frattiniIndex M B ≤ Module.finrank R Q := by
  have hdim_step : ∀ i : ℕ,
      Module.finrank R ↥(frattiniSeries M B i).toSubmodule ≤ Module.finrank R Q - i := by
    intro i
    induction i with
    | zero =>
      rw [frattiniSeries_zero, DialgebraSubalgebra.toSubmodule_top, finrank_top, Nat.sub_zero]
    | succ i ihi =>
      set Fi := frattiniSeries M B i
      by_cases hFi : Module.finrank R ↥Fi.toSubmodule = 0
      · have hle : frattiniSeries M B (i + 1) ≤ Fi := by
          rw [frattiniSeries_succ]
          exact Fi.mapSubtype_le _
        have hsub : Module.finrank R ↥(frattiniSeries M B (i + 1)).toSubmodule ≤
            Module.finrank R ↥Fi.toSubmodule := Submodule.finrank_mono hle
        omega
      · let eFi : ↥Fi ≃ₗ[R] ↥Fi.toSubmodule :=
          { toFun := fun x ↦ ⟨x.1, x.2⟩
            invFun := fun x ↦ ⟨x.1, x.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have _ : FiniteDimensional R ↥Fi := LinearEquiv.finiteDimensional eFi.symm
        have hbot_lt : (⊥ : DialgebraSubalgebra Fi.restrictMul Fi.restrictBr) < ⊤ := by
          refine lt_of_le_of_ne bot_le fun hbot ↦ hFi ?_
          have h0 : Module.finrank R ↥Fi = 0 := by
            rw [← finrank_top R ↥Fi, ← DialgebraSubalgebra.toSubmodule_top, ← hbot,
              DialgebraSubalgebra.toSubmodule_bot, finrank_bot]
          rwa [← LinearEquiv.finrank_eq eFi]
        obtain ⟨C, hC_coatom, _⟩ := exists_coatom_ge_of_lt_top hbot_lt
        have hlt_sub : frattiniSeries M B (i + 1) < Fi := by
          rw [frattiniSeries_succ]
          refine lt_of_le_of_ne (Fi.mapSubtype_le _) fun heq ↦ hC_coatom.1 ?_
          ext z
          simp only [DialgebraSubalgebra.mem_top, iff_true]
          have hz_map : z.1 ∈ Fi.mapSubtype (frattiniSubalgebra Fi.restrictMul Fi.restrictBr) :=
            heq.symm ▸ z.2
          rcases DialgebraSubalgebra.mem_mapSubtype.mp hz_map with ⟨hzFi, hzF⟩
          have hz_eq : z = ⟨z.1, hzFi⟩ := rfl
          rw [hz_eq]
          exact (mem_frattiniSubalgebra.mp hzF) C hC_coatom
        have hlt_dim : Module.finrank R ↥(frattiniSeries M B (i + 1)).toSubmodule <
            Module.finrank R ↥Fi.toSubmodule := Submodule.finrank_lt_finrank_of_lt hlt_sub
        omega
  have hbot : frattiniSeries M B (Module.finrank R Q) = ⊥ := by
    have h0 := hdim_step (Module.finrank R Q)
    rw [Nat.sub_self, Nat.le_zero] at h0
    apply DialgebraSubalgebra.toSubmodule_injective
    rw [DialgebraSubalgebra.toSubmodule_bot]
    exact Submodule.finrank_eq_zero.mp h0
  rw [frattiniIndex_def]
  exact Nat.sInf_le hbot

/-- **Corollary 4.20 (part 1)** (`Jin_Hong_4_27__arxiv.tex:L953-955`): in a nilpotent transposed
Poisson algebra `(P, ·, B)`, `F_i ⊆ P^(i)` for every `i : ℕ`. -/
theorem frattiniSeries_le_derivedSeries_of_nilpotent {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket)
    (hnil : IsDialgebraNilpotent (LinearMap.mul K P) B (⊤ : Submodule K P)) :
    ∀ i : ℕ, (frattiniSeries (LinearMap.mul K P) B i).toSubmodule ≤
      derivedSeries (LinearMap.mul K P) B ⊤ i
  | 0 => by rw [frattiniSeries_zero, DialgebraSubalgebra.toSubmodule_top, derivedSeries_zero]
  | i + 1 => by
      let Fi := frattiniSeries (LinearMap.mul K P) B i
      have hFi_nil : IsDialgebraNilpotent (LinearMap.mul K ↥Fi) Fi.restrictBr
          (⊤ : Submodule K ↥Fi) := by
        simp only [isDialgebraNilpotent_iff, DialgebraSubalgebra.linearMap_mul_eq_restrictMul]
        rcases isDialgebraNilpotent_iff.mp hnil with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        have hmap := map_lowerCentralSeries_subtype Fi m
        have hle := (lowerCentralSeries_mono (le_top : Fi.toSubmodule ≤ ⊤) m).trans hm.le
        rw [eq_bot_iff.mpr hle] at hmap
        rw [eq_bot_iff]
        intro x hx
        have hx0 : (x : P) ∈ (⊥ : Submodule K P) := hmap ▸ Submodule.mem_map_of_mem hx
        rw [Submodule.mem_bot] at hx0 ⊢
        exact Subtype.ext hx0
      have hFi_tp : Fi.restrictBr.IsTransposedPoissonBracket :=
        Fi.isTransposedPoissonBracket_restrictBr hB
      have hFFi := frattiniSubalgebra_eq_derived_of_nilpotent hFi_tp hFi_nil
      have hstep : (frattiniSeries (LinearMap.mul K P) B (i + 1)).toSubmodule =
          lowerCentralSeries (LinearMap.mul K P) B Fi.toSubmodule 1 := by
        rw [frattiniSeries_succ, ← map_lowerCentralSeries_subtype Fi 1]
        ext x
        simp only [DialgebraSubalgebra.mem_toSubmodule, DialgebraSubalgebra.mem_mapSubtype,
          Submodule.mem_map, Submodule.coe_subtype]
        constructor
        · rintro ⟨hxFi, hxF⟩
          refine ⟨⟨x, hxFi⟩, ?_, rfl⟩
          rw [← DialgebraSubalgebra.linearMap_mul_eq_restrictMul, ← hFFi]
          exact hxF
        · rintro ⟨u, hu, rfl⟩
          refine ⟨u.2, ?_⟩
          change (⟨u.1, u.2⟩ : ↥Fi) ∈ (frattiniSubalgebra Fi.restrictMul Fi.restrictBr).toSubmodule
          rw [← DialgebraSubalgebra.linearMap_mul_eq_restrictMul, hFFi,
            DialgebraSubalgebra.linearMap_mul_eq_restrictMul]
          exact hu
      rw [hstep, lowerCentralSeries_one, derivedSeries_succ]
      have ihi := frattiniSeries_le_derivedSeries_of_nilpotent hB hnil i
      exact sup_le_sup (bilinSpan_mono ihi ihi) (bilinSpan_mono ihi ihi)

/-- **Corollary 4.20 (part 2)** (`Jin_Hong_4_27__arxiv.tex:L953-955`): in a nilpotent transposed
Poisson algebra `(P, ·, B)`, the Frattini index is bounded above by the solvable index (`f ≤ d`). -/
theorem frattiniIndex_le_solvableIndex_of_nilpotent {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket)
    (hnil : IsDialgebraNilpotent (LinearMap.mul K P) B (⊤ : Submodule K P)) :
    frattiniIndex (LinearMap.mul K P) B ≤ solvableIndex (LinearMap.mul K P) B ⊤ := by
  have hsol : IsDialgebraSolvable (LinearMap.mul K P) B ⊤ := by
    have := isDialgebraSolvable_of_isDialgebraNilpotent
      (A := (⊤ : DialgebraSubalgebra (LinearMap.mul K P) B))
      (by rwa [DialgebraSubalgebra.toSubmodule_top])
    rwa [DialgebraSubalgebra.toSubmodule_top] at this
  have hne : {m : ℕ | derivedSeries (LinearMap.mul K P) B ⊤ m = ⊥}.Nonempty :=
    isDialgebraSolvable_iff.mp hsol
  let d := solvableIndex (LinearMap.mul K P) B ⊤
  have hd_mem : derivedSeries (LinearMap.mul K P) B ⊤ d = ⊥ :=
    Nat.sInf_mem hne
  have hFd_bot : frattiniSeries (LinearMap.mul K P) B d = ⊥ := by
    apply DialgebraSubalgebra.toSubmodule_injective
    rw [DialgebraSubalgebra.toSubmodule_bot]
    exact eq_bot_iff.mpr ((frattiniSeries_le_derivedSeries_of_nilpotent hB hnil d).trans hd_mem.le)
  rw [frattiniIndex_def]
  exact Nat.sInf_le hFd_bot

/-- **Theorem 4.21 (`\label{FP-Pnil}`, `Jin_Hong_4_27__arxiv.tex:L967-969`)**: in a
finite-dimensional Lie-nilpotent transposed Poisson algebra `(P, ·, B)`, if `F(P) = P^1`, then `P`
is nilpotent. -/
theorem isDialgebraNilpotent_of_frattiniSubalgebra_eq_derived [FiniteDimensional K P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hLie : IsLieNilpotent B (⊤ : Submodule K P))
    (hFP : (frattiniSubalgebra (LinearMap.mul K P) B).toSubmodule =
      lowerCentralSeries (LinearMap.mul K P) B ⊤ 1) :
    IsDialgebraNilpotent (LinearMap.mul K P) B (⊤ : Submodule K P) := by
  have hall : ∀ M : DialgebraSubalgebra (LinearMap.mul K P) B, IsCoatom M →
      ∃ I : DialgebraIdeal (LinearMap.mul K P) B, I.toSubalgebra = M := by
    intro M hM
    have hP1_le_M : lowerCentralSeries (LinearMap.mul K P) B ⊤ 1 ≤ M.toSubmodule := by
      rw [← hFP]
      intro x hx
      exact (mem_frattiniSubalgebra.mp hx) M hM
    refine ⟨mkTPIdeal hB M.toSubmodule (fun p x _ ↦ hP1_le_M ?_) (fun p x _ ↦ hP1_le_M ?_),
      DialgebraSubalgebra.ext fun _ ↦ Iff.rfl⟩
    · rw [lowerCentralSeries_one]
      exact Submodule.mem_sup_left (apply_mem_bilinSpan trivial trivial)
    · rw [lowerCentralSeries_one]
      exact Submodule.mem_sup_right (apply_mem_bilinSpan trivial trivial)
  rcases (coatom_is_ideal_iff_nilpotent_or_principal_decomp hB hLie).mp hall with
    hnil | ⟨e, he_princ, hd⟩
  · exact hnil
  · exfalso
    let N := nilRadical (LinearMap.mul K P) B
    rcases isInternalAlgebraDirectSum_iff.mp hd with ⟨hcompl, _, _, _, _⟩
    have he_not_N : e ∉ N.toSubalgebra := by
      intro heN
      have hmem : e ∈ (idempotentSpanSubalgebra hB he_princ.1).toSubmodule ⊓
          N.toSubalgebra.toSubmodule :=
        ⟨Submodule.mem_span_singleton_self e, DialgebraIdeal.mem_toSubalgebra.mp heN⟩
      rw [hcompl.inf_eq_bot] at hmem
      exact he_princ.2.1 ((Submodule.mem_bot K).mp hmem)
    have hN_coatom : IsCoatom N.toSubalgebra := by
      refine ⟨fun htop ↦ he_not_N (htop ▸ DialgebraSubalgebra.mem_top e), fun T hNT ↦ ?_⟩
      have hex_z : ∃ z ∈ T, z ∉ N.toSubalgebra := by
        by_contra hall_z
        push Not at hall_z
        exact hNT.ne (le_antisymm hNT.le hall_z)
      obtain ⟨z, hzT, hzN⟩ := hex_z
      have hz_sup : z ∈ (K ∙ e) ⊔ N.toSubmodule := hcompl.sup_eq_top ▸ trivial
      rcases Submodule.mem_sup.mp hz_sup with ⟨u, hu, n, hn, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      have hc_ne : c ≠ 0 := by
        rintro rfl
        rw [zero_smul, zero_add] at hzN
        exact hzN (DialgebraIdeal.mem_toSubalgebra.mpr hn)
      have heT : e ∈ T := by
        have hceT : c • e ∈ T := by
          have heq : c • e = (c • e + n) - n := by abel
          rw [heq]
          exact T.sub_mem hzT (hNT.le (DialgebraIdeal.mem_toSubalgebra.mpr hn))
        have := T.smul_mem c⁻¹ hceT
        rwa [inv_smul_smul₀ hc_ne] at this
      ext w
      simp only [DialgebraSubalgebra.mem_top, iff_true]
      have hw_sup : w ∈ (K ∙ e) ⊔ N.toSubmodule := hcompl.sup_eq_top ▸ trivial
      rcases Submodule.mem_sup.mp hw_sup with ⟨u₂, hu₂, n₂, hn₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu₂ with ⟨d, rfl⟩
      exact T.add_mem (T.smul_mem d heT) (hNT.le (DialgebraIdeal.mem_toSubalgebra.mpr hn₂))
    have he_P1 : e ∈ lowerCentralSeries (LinearMap.mul K P) B ⊤ 1 := by
      rw [← he_princ.1.eq, lowerCentralSeries_one]
      exact Submodule.mem_sup_left (apply_mem_bilinSpan trivial trivial)
    rw [← hFP] at he_P1
    exact he_not_N ((mem_frattiniSubalgebra.mp he_P1) N.toSubalgebra hN_coatom)

end FrattiniDerivedAndSeries

end Papers.arxiv_2604_25586
