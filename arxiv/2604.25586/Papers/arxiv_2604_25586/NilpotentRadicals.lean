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

public import Papers.arxiv_2604_25586.Nilpotency
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Nilpotent Radicals of Transposed Poisson Algebras

This module formalizes Section 3.2 of Jin and Hong (`arXiv:2604.25586v1`) under standard Lean
axioms: minimal ideals inside nilpotent ideals annihilate them, the derived Lie ideal `[P, P]` of a
finite-dimensional Lie-nilpotent transposed Poisson algebra is nilpotent, `Ann_L(P) ⊆ Ann_A([P,P])`,
and the nilpotent radical coincides with the associative nilpotent radical (`Nil(P) = Nil_A(P)`).

## Main declarations

- `Papers.«arxiv-2604.25586».minimalIdeal_le_annihilator`: Lemma 3.7
  (`\label{minimalideal-Annlem}`).
- `Papers.«arxiv-2604.25586».isDialgebraNilpotent_derivedLieIdeal`: Theorem 3.8
  (`\label{Lienil-assonil}`).
- `Papers.«arxiv-2604.25586».annL_top_le_annA_derivedLie`,
  `Papers.«arxiv-2604.25586».annA_derivedLie_ne_bot_of_isLieNilpotent`: Remark 3.9 (L700–706).
- `Papers.«arxiv-2604.25586».assocNilRadicalIdeal`,
  `Papers.«arxiv-2604.25586».isDialgebraNilpotent_assocNilRadical`,
  `Papers.«arxiv-2604.25586».nilRadical_toSubmodule_eq_assocNilRadical`: Corollary 3.10
  (`\label{N=N_A}`).

## Source correspondence

From `Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v1`, §3.2):
- Lemma `\label{minimalideal-Annlem}` (L669–671): `minimalIdeal_le_annihilator`.
- Theorem `\label{Lienil-assonil}` (L685–687): `isDialgebraNilpotent_derivedLieIdeal`.
- Remark 3.9 (L700–706): `annL_top_le_annA_derivedLie`,
  `annA_derivedLie_ne_bot_of_annL_top_ne_bot`, `annA_derivedLie_ne_bot_of_isLieNilpotent`.
- Corollary `\label{N=N_A}` (L708–710): `assocNilRadicalIdeal`,
  `isDialgebraNilpotent_assocNilRadical`, `nilRadical_toSubmodule_eq_assocNilRadical`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2604_25586

/-! ### 1. Minimal Ideals and Annihilators (Lemma 3.7) -/

section MinimalIdealAnnihilator

private lemma eq_zero_of_two_nsmul_eq_zero (K : Type*) [Field K] [NeZero (2 : K)]
    {P : Type*} [AddCommGroup P] [Module K P] {x : P} (h : (2 : ℕ) • x = 0) : x = 0 := by
  have h2 : (2 : K) • x = 0 := by
    rwa [← Nat.cast_ofNat (n := 2) (R := K), Nat.cast_smul_eq_nsmul]
  exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne 2)

variable {K P : Type*} [Field K] [NeZero (2 : K)] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

/-- Monotonicity of `lieLowerCentralSeries` in the submodule argument. -/
theorem lieLowerCentralSeries_mono {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    (B : Q →ₗ[R] Q →ₗ[R] Q) {U V : Submodule R Q} (h : U ≤ V) :
    ∀ k : ℕ, lieLowerCentralSeries B U k ≤ lieLowerCentralSeries B V k
  | 0 => by simpa only [lieLowerCentralSeries_zero] using h
  | k + 1 => by
      rw [lieLowerCentralSeries_succ, lieLowerCentralSeries_succ]
      exact bilinSpan_mono h (lieLowerCentralSeries_mono B h k)

/-- If `A` is a minimal ideal of a transposed Poisson algebra `(P, ·, B)` contained in a
Lie-nilpotent ideal `N`, then `[N, A] = 0` (`A ⊆ Ann_L(N)`). -/
theorem minimalIdeal_le_annL_of_isLieNilpotent {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket)
    {A N : DialgebraIdeal (LinearMap.mul K P) B}
    (hA : IsAtom A) (hN : IsLieNilpotent B N.toSubmodule) (hAN : A ≤ N) :
    A.toSubmodule ≤ annL B N.toSubmodule := by
  have hbr_le : brIdeal hB N A ≤ A := by
    rw [DialgebraIdeal.le_iff_toSubmodule_le, toSubmodule_brIdeal, bilinSpan_le_iff]
    intro x _ a ha
    exact A.br_mem_left x ha
  rcases hA.le_iff.mp hbr_le with hbot | heq
  · intro a ha
    rw [mem_annL]
    intro x hx
    have h0 : B x a = 0 := by
      have hmem : B x a ∈ (brIdeal hB N A).toSubmodule := by
        rw [toSubmodule_brIdeal]
        exact apply_mem_bilinSpan hx ha
      rw [hbot, DialgebraIdeal.toSubmodule_bot] at hmem
      exact (Submodule.mem_bot K).mp hmem
    rw [hB.skew, h0, neg_zero]
  · exfalso
    have hind : ∀ k : ℕ, A.toSubmodule ≤ lieLowerCentralSeries B N.toSubmodule k := by
      intro k
      induction k with
      | zero =>
        simpa only [lieLowerCentralSeries_zero] using
          DialgebraIdeal.le_iff_toSubmodule_le.mp hAN
      | succ m ihm =>
        rw [lieLowerCentralSeries_succ, ← heq, toSubmodule_brIdeal]
        exact bilinSpan_mono le_rfl ihm
    rcases isLieNilpotent_iff.mp hN with ⟨m, hm⟩
    have hAbot : A = ⊥ := by
      apply DialgebraIdeal.toSubmodule_injective
      rw [DialgebraIdeal.toSubmodule_bot]
      exact eq_bot_iff.mpr ((hind m).trans hm.le)
    exact hA.1 hAbot

/-- **Lemma 3.7 (`\label{minimalideal-Annlem}`, `Jin_Hong_4_27__arxiv.tex:L669-671`)**: if `A` is a
minimal ideal and `N` is a nilpotent ideal of a transposed Poisson algebra `(P, ·, B)` with
`A ≤ N`, then `A ≤ Ann_P(N)`. -/
theorem minimalIdeal_le_annihilator {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket)
    {A N : DialgebraIdeal (LinearMap.mul K P) B}
    (hA : IsAtom A) (hN : IsDialgebraNilpotent (LinearMap.mul K P) B N.toSubmodule)
    (hAN : A ≤ N) :
    A.toSubmodule ≤ annihilator (LinearMap.mul K P) B N.toSubmodule := by
  have hN_sub : IsDialgebraNilpotent (LinearMap.mul K P) B N.toSubalgebra.toSubmodule := by
    rwa [DialgebraIdeal.toSubalgebra_toSubmodule]
  have ⟨hN_assoc, hN_lie⟩ :=
    (isDialgebraNilpotent_subalgebra_iff_assoc_and_lie hB N.toSubalgebra).mp hN_sub
  rw [DialgebraIdeal.toSubalgebra_toSubmodule] at hN_assoc hN_lie
  have hannL : A.toSubmodule ≤ annL B N.toSubmodule :=
    minimalIdeal_le_annL_of_isLieNilpotent hB hA hN_lie hAN
  let U : Submodule K P := bilinSpan (LinearMap.mul K P) N.toSubmodule A.toSubmodule
  have hU_mul : ∀ p : P, ∀ x ∈ U, p * x ∈ U := by
    intro p x hx
    refine bilinSpan_induction (motive := fun y ↦ p * y ∈ U) hx ?_ (by simp)
      (fun u v hu hv ↦ mul_add p u v ▸ U.add_mem hu hv)
      (fun c u hu ↦ mul_smul_comm c p u ▸ U.smul_mem c hu)
    intro n hn a ha
    change p * (n * a) ∈ U
    rw [← mul_assoc]
    exact apply_mem_bilinSpan (N.mul_mem_left p hn) ha
  have hU_br : ∀ p : P, ∀ x ∈ U, B p x ∈ U := by
    intro p x hx
    refine bilinSpan_induction (motive := fun y ↦ B p y ∈ U) hx ?_ (by simp)
      (fun u v hu hv ↦ (map_add (B p) u v).symm ▸ U.add_mem hu hv)
      (fun c u hu ↦ (map_smul (B p) c u).symm ▸ U.smul_mem c hu)
    intro n hn a ha
    change B p (n * a) ∈ U
    have htl := hB.transposedLeibniz a p n
    have hanp : B a (n * p) = 0 :=
      (mem_annL.mp (hannL ha)) (n * p) (N.mul_mem_right p hn)
    rw [hanp, add_zero] at htl
    have hna : B (n * a) p = (2 : ℕ) • (n * B a p) := htl.symm
    have hmem : n * B a p ∈ U := apply_mem_bilinSpan hn (A.br_mem_right p ha)
    rw [hB.skew p (n * a), hna]
    exact U.neg_mem (U.nsmul_mem hmem 2)
  let J : DialgebraIdeal (LinearMap.mul K P) B := mkTPIdeal hB U hU_mul hU_br
  have hJ_le : J ≤ A := by
    rw [DialgebraIdeal.le_iff_toSubmodule_le, show J.toSubmodule = U from rfl, bilinSpan_le_iff]
    intro n _ a ha
    exact A.mul_mem_left n ha
  rcases hA.le_iff.mp hJ_le with hJbot | hJA
  · intro a ha
    rw [mem_annihilator]
    intro n hn
    have hmul0 : n * a = 0 := by
      have hmem : n * a ∈ J.toSubmodule := apply_mem_bilinSpan hn ha
      rw [hJbot, DialgebraIdeal.toSubmodule_bot] at hmem
      exact (Submodule.mem_bot K).mp hmem
    have hamul0 : a * n = 0 := by rw [mul_comm, hmul0]
    have hbr0 : B a n = 0 := (mem_annL.mp (hannL ha)) n hn
    have hbr0' : B n a = 0 := by rw [hB.skew, hbr0, neg_zero]
    exact ⟨hamul0, hmul0, hbr0, hbr0'⟩
  · exfalso
    have hind : ∀ k : ℕ, A.toSubmodule ≤ assocLowerCentralSeries K N.toSubmodule k := by
      intro k
      induction k with
      | zero =>
        simpa only [assocLowerCentralSeries_zero] using
          DialgebraIdeal.le_iff_toSubmodule_le.mp hAN
      | succ m ihm =>
        rw [assocLowerCentralSeries_succ, ← congr_arg DialgebraIdeal.toSubmodule hJA]
        exact bilinSpan_mono le_rfl ihm
    rcases isAssocNilpotent_iff.mp hN_assoc with ⟨m, hm⟩
    have hAbot : A = ⊥ := by
      apply DialgebraIdeal.toSubmodule_injective
      rw [DialgebraIdeal.toSubmodule_bot]
      exact eq_bot_iff.mpr ((hind m).trans hm.le)
    exact hA.1 hAbot

end MinimalIdealAnnihilator

/-! ### 2. Nilpotency of `[P, P]` in Lie-Nilpotent Algebras (Theorem 3.8 & Remark 3.9) -/

section DerivedLieNilpotency

/-- Image of `lieLowerCentralSeries` under `QuotientDialgebra.mkQ`. -/
theorem map_lieLowerCentralSeries_quotientMk {K P : Type*} [CommRing K] [AddCommGroup P]
    [Module K P] {M B : P →ₗ[K] P →ₗ[K] P} (I : DialgebraIdeal M B) :
    ∀ k : ℕ,
      (lieLowerCentralSeries B (⊤ : Submodule K P) k).map (QuotientDialgebra.mkQ I) =
        lieLowerCentralSeries (QuotientDialgebra.br I) ⊤ k
  | 0 => by
      simp only [lieLowerCentralSeries_zero]
      exact (Submodule.map_top (QuotientDialgebra.mkQ I)).trans
        (LinearMap.range_eq_top.mpr (QuotientDialgebra.mkQ_surjective I))
  | k + 1 => by
      rw [lieLowerCentralSeries_succ, lieLowerCentralSeries_succ,
        map_bilinSpan_of_intertwine (QuotientDialgebra.mkQ I) B (QuotientDialgebra.br I)
          (QuotientDialgebra.br_mkQ I),
        map_lieLowerCentralSeries_quotientMk I k]
      have htop : (⊤ : Submodule K P).map (QuotientDialgebra.mkQ I) = ⊤ :=
        (Submodule.map_top (QuotientDialgebra.mkQ I)).trans
          (LinearMap.range_eq_top.mpr (QuotientDialgebra.mkQ_surjective I))
      rw [htop]

/-- Quotients of Lie-nilpotent dialgebras are Lie-nilpotent. -/
theorem isLieNilpotent_quotient {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]
    {M B : P →ₗ[K] P →ₗ[K] P} (I : DialgebraIdeal M B)
    (h : IsLieNilpotent B (⊤ : Submodule K P)) :
    IsLieNilpotent (QuotientDialgebra.br I) ⊤ := by
  rcases isLieNilpotent_iff.mp h with ⟨m, hm⟩
  refine isLieNilpotent_iff.mpr ⟨m, ?_⟩
  rw [← map_lieLowerCentralSeries_quotientMk I m, hm, Submodule.map_bot]

/-- Image of `assocLowerCentralSeries` under `QuotientDialgebra.mkQ`. -/
theorem map_assocLowerCentralSeries_quotientMk {K P : Type*} [CommRing K] [NonUnitalCommRing P]
    [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    {B : P →ₗ[K] P →ₗ[K] P} (I : DialgebraIdeal (LinearMap.mul K P) B) (U : Submodule K P) :
    ∀ k : ℕ,
      (assocLowerCentralSeries K U k).map (QuotientDialgebra.mkQ I) =
        assocLowerCentralSeries K (U.map (QuotientDialgebra.mkQ I)) k
  | 0 => by simp only [assocLowerCentralSeries_zero]
  | k + 1 => by
      rw [assocLowerCentralSeries_succ, assocLowerCentralSeries_succ,
        map_bilinSpan_of_intertwine (QuotientDialgebra.mkQ I) (LinearMap.mul K P)
          (LinearMap.mul K (QuotientDialgebra I))
          (fun x y ↦ (QuotientDialgebra.mkQ_mul I x y).symm),
        map_assocLowerCentralSeries_quotientMk I U k]

/-- Existence of a minimal ideal contained in any nonzero ideal of a finite-dimensional dialgebra.
-/
theorem exists_atom_le_of_ne_bot {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
    [FiniteDimensional K P] {M B : P →ₗ[K] P →ₗ[K] P}
    {D : DialgebraIdeal M B} (hD : D ≠ ⊥) :
    ∃ A : DialgebraIdeal M B, IsAtom A ∧ A ≤ D := by
  classical
  have hD_sub_ne : D.toSubmodule ≠ ⊥ := fun h ↦
    hD (DialgebraIdeal.toSubmodule_injective (h.trans DialgebraIdeal.toSubmodule_bot.symm))
  have hD_pos : 0 < Module.finrank K ↥D.toSubmodule :=
    Nat.pos_of_ne_zero fun h0 ↦ hD_sub_ne (Submodule.finrank_eq_zero.mp h0)
  let S : Finset ℕ := (Finset.Icc 1 (Module.finrank K P)).filter fun d ↦
    ∃ I : DialgebraIdeal M B, I ≠ ⊥ ∧ I ≤ D ∧ Module.finrank K ↥I.toSubmodule = d
  have hS_ne : S.Nonempty :=
    ⟨Module.finrank K ↥D.toSubmodule, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hD_pos, Submodule.finrank_le _⟩, D, hD, le_rfl, rfl⟩⟩
  rcases (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2 with ⟨A, hA_ne, hAD, hAdim⟩
  refine ⟨A, ⟨hA_ne, fun J hJA ↦ ?_⟩, hAD⟩
  by_contra hJ_ne
  have hJ_sub_ne : J.toSubmodule ≠ ⊥ := fun h ↦
    hJ_ne (DialgebraIdeal.toSubmodule_injective (h.trans DialgebraIdeal.toSubmodule_bot.symm))
  have hJ_pos : 1 ≤ Module.finrank K ↥J.toSubmodule :=
    Nat.pos_of_ne_zero fun h0 ↦ hJ_sub_ne (Submodule.finrank_eq_zero.mp h0)
  have hJ_lt : Module.finrank K ↥J.toSubmodule < S.min' hS_ne := by
    rw [← hAdim]
    exact Submodule.finrank_lt_finrank_of_lt hJA
  have hJ_mem : Module.finrank K ↥J.toSubmodule ∈ S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hJ_pos, Submodule.finrank_le _⟩, J, hJ_ne, hJA.le.trans hAD, rfl⟩
  exact Nat.not_lt_of_ge (Finset.min'_le S _ hJ_mem) hJ_lt

private lemma isDialgebraNilpotent_derivedLie_aux {K : Type*} [Field K] [NeZero (2 : K)] :
    ∀ (n : ℕ) {P : Type*} [NonUnitalCommRing P] [Module K P]
      [IsScalarTower K P P] [SMulCommClass K P P] [FiniteDimensional K P]
      {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket),
      Module.finrank K P = n →
      IsLieNilpotent B (⊤ : Submodule K P) →
      IsDialgebraNilpotent (LinearMap.mul K P) B (brIdeal hB ⊤ ⊤).toSubmodule := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P _ _ _ _ _ B hB hdim hLie
    set D := brIdeal hB ⊤ ⊤
    by_cases hD : D = ⊥
    · refine isDialgebraNilpotent_iff.mpr ⟨0, ?_⟩
      rw [hD, DialgebraIdeal.toSubmodule_bot, lowerCentralSeries_zero]
    · obtain ⟨M, hM_atom, hMD⟩ := exists_atom_le_of_ne_bot hD
      have hM_annL : M.toSubmodule ≤ annL B (⊤ : Submodule K P) := by
        simpa only [DialgebraIdeal.toSubmodule_top] using
          minimalIdeal_le_annL_of_isLieNilpotent hB hM_atom
            (by simpa only [DialgebraIdeal.toSubmodule_top] using hLie)
            (le_top : M ≤ ⊤)
      have hM_sub_ne : M.toSubmodule ≠ ⊥ := fun h ↦
        hM_atom.1 (DialgebraIdeal.toSubmodule_injective
          (h.trans DialgebraIdeal.toSubmodule_bot.symm))
      have hM_pos : 0 < Module.finrank K ↥M.toSubmodule :=
        Nat.pos_of_ne_zero fun h0 ↦ hM_sub_ne (Submodule.finrank_eq_zero.mp h0)
      let hQ_equiv := QuotientDialgebra.toSubmoduleQuotientEquiv M
      have _ : FiniteDimensional K (QuotientDialgebra M) :=
        LinearEquiv.finiteDimensional hQ_equiv.symm
      have hQ_lt : Module.finrank K (QuotientDialgebra M) < n := by
        have hadd := Submodule.finrank_quotient_add_finrank M.toSubmodule
        rw [hdim, ← LinearEquiv.finrank_eq hQ_equiv] at hadd
        omega
      have hBQ : (QuotientDialgebra.br M).IsTransposedPoissonBracket :=
        QuotientDialgebra.isTransposedPoissonBracket_br hB
      have hQ_lie : IsLieNilpotent (QuotientDialgebra.br M) ⊤ :=
        isLieNilpotent_quotient M hLie
      have hQ_nil := ih (Module.finrank K (QuotientDialgebra M)) hQ_lt hBQ rfl hQ_lie
      have hQ_assoc : IsAssocNilpotent K (brIdeal hBQ ⊤ ⊤).toSubmodule := by
        have hsub : IsDialgebraNilpotent (LinearMap.mul K (QuotientDialgebra M))
            (QuotientDialgebra.br M) (brIdeal hBQ ⊤ ⊤).toSubalgebra.toSubmodule := by
          rwa [DialgebraIdeal.toSubalgebra_toSubmodule]
        exact ((isDialgebraNilpotent_subalgebra_iff_assoc_and_lie hBQ
          (brIdeal hBQ ⊤ ⊤).toSubalgebra).mp hsub).1
      rcases isAssocNilpotent_iff.mp hQ_assoc with ⟨m, hm⟩
      have hD_map : D.toSubmodule.map (QuotientDialgebra.mkQ M) =
          (brIdeal hBQ ⊤ ⊤).toSubmodule := by
        rw [toSubmodule_brIdeal, toSubmodule_brIdeal, DialgebraIdeal.toSubmodule_top,
          DialgebraIdeal.toSubmodule_top,
          map_bilinSpan_of_intertwine (QuotientDialgebra.mkQ M) B (QuotientDialgebra.br M)
            (QuotientDialgebra.br_mkQ M)]
        have htop : (⊤ : Submodule K P).map (QuotientDialgebra.mkQ M) = ⊤ :=
          (Submodule.map_top (QuotientDialgebra.mkQ M)).trans
            (LinearMap.range_eq_top.mpr (QuotientDialgebra.mkQ_surjective M))
        rw [htop]
      have hm_le_M : assocLowerCentralSeries K D.toSubmodule m ≤ M.toSubmodule := by
        have hmap := map_assocLowerCentralSeries_quotientMk M D.toSubmodule m
        rw [hD_map, hm] at hmap
        intro x hx
        rw [← QuotientDialgebra.ker_mkQ M, LinearMap.mem_ker]
        have hx0 : QuotientDialgebra.mkQ M x ∈ (⊥ : Submodule K (QuotientDialgebra M)) :=
          hmap ▸ Submodule.mem_map_of_mem hx
        exact (Submodule.mem_bot K).mp hx0
      have hDM_bot : bilinSpan (LinearMap.mul K P) D.toSubmodule M.toSubmodule = ⊥ := by
        rw [bilinSpan_eq_bot_iff]
        intro u hu z hz
        rw [toSubmodule_brIdeal, DialgebraIdeal.toSubmodule_top] at hu
        refine bilinSpan_induction (motive := fun w ↦ LinearMap.mul K P w z = 0) hu ?_ (by simp)
          (fun a b ha hb ↦ by
            simp only [LinearMap.mul_apply'] at ha hb ⊢
            rw [add_mul, ha, hb, add_zero])
          (fun c a ha ↦ by
            simp only [LinearMap.mul_apply'] at ha ⊢
            rw [smul_mul_assoc, ha, smul_zero])
        intro x _ y _
        change B x y * z = 0
        rw [mul_comm]
        have htl := hB.transposedLeibniz x y z
        have hzx : B (z * x) y = 0 :=
          (mem_annL.mp (hM_annL (M.mul_mem_right x hz))) y trivial
        have hzy : B x (z * y) = 0 := by
          rw [hB.skew]
          have h0 : B (z * y) x = 0 :=
            (mem_annL.mp (hM_annL (M.mul_mem_right y hz))) x trivial
          rw [h0, neg_zero]
        rw [hzx, hzy, add_zero] at htl
        exact eq_zero_of_two_nsmul_eq_zero K htl
      have hD_assoc : IsAssocNilpotent K D.toSubmodule := by
        refine isAssocNilpotent_iff.mpr ⟨m + 1, eq_bot_iff.mpr ?_⟩
        rw [assocLowerCentralSeries_succ]
        exact (bilinSpan_mono le_rfl hm_le_M).trans hDM_bot.le
      have hD_lie : IsLieNilpotent B D.toSubmodule := by
        rcases isLieNilpotent_iff.mp hLie with ⟨s, hs⟩
        exact isLieNilpotent_iff.mpr ⟨s, eq_bot_iff.mpr
          ((lieLowerCentralSeries_mono B (le_top : D.toSubmodule ≤ ⊤) s).trans hs.le)⟩
      have hsub := (isDialgebraNilpotent_subalgebra_iff_assoc_and_lie hB D.toSubalgebra).mpr
        ⟨by rwa [DialgebraIdeal.toSubalgebra_toSubmodule],
         by rwa [DialgebraIdeal.toSubalgebra_toSubmodule]⟩
      rwa [DialgebraIdeal.toSubalgebra_toSubmodule] at hsub

/-- **Theorem 3.8 (`\label{Lienil-assonil}`, `Jin_Hong_4_27__arxiv.tex:L685-687`)**: in a
finite-dimensional Lie-nilpotent transposed Poisson algebra `(P, ·, B)`, the derived Lie ideal
`[P, P]` (`brIdeal hB ⊤ ⊤`) is a nilpotent ideal of `P`. -/
theorem isDialgebraNilpotent_derivedLieIdeal {K P : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalCommRing P] [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    [FiniteDimensional K P] {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (hLie : IsLieNilpotent B (⊤ : Submodule K P)) :
    IsDialgebraNilpotent (LinearMap.mul K P) B (brIdeal hB ⊤ ⊤).toSubmodule :=
  isDialgebraNilpotent_derivedLie_aux (Module.finrank K P) hB rfl hLie

/-- **Remark 3.9 (part 1)** (`Jin_Hong_4_27__arxiv.tex:L700-706`): for any transposed Poisson
algebra `(P, ·, B)`, `Ann_L(P) ⊆ Ann_A([P, P])`. -/
theorem annL_top_le_annA_derivedLie {K P : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalCommRing P] [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket) :
    annL B (⊤ : Submodule K P) ≤ annA K (brIdeal hB ⊤ ⊤).toSubmodule := by
  intro z hz
  rw [mem_annA]
  intro u hu
  rw [toSubmodule_brIdeal, DialgebraIdeal.toSubmodule_top] at hu
  refine bilinSpan_induction (motive := fun w ↦ z * w = 0) hu ?_ (mul_zero z)
    (fun a b ha hb ↦ by rw [mul_add, ha, hb, add_zero])
    (fun c a ha ↦ by rw [mul_smul_comm, ha, smul_zero])
  intro x _ y _
  have hz_id : z ∈ annLIdeal hB ⊤ := by
    rw [← DialgebraIdeal.mem_toSubmodule, toSubmodule_annLIdeal, DialgebraIdeal.toSubmodule_top]
    exact hz
  have hzx_mem : z * x ∈ annL B (⊤ : Submodule K P) := by
    have := (annLIdeal hB ⊤).mul_mem_right x hz_id
    rwa [← DialgebraIdeal.mem_toSubmodule, toSubmodule_annLIdeal,
      DialgebraIdeal.toSubmodule_top] at this
  have hzy_mem : z * y ∈ annL B (⊤ : Submodule K P) := by
    have := (annLIdeal hB ⊤).mul_mem_right y hz_id
    rwa [← DialgebraIdeal.mem_toSubmodule, toSubmodule_annLIdeal,
      DialgebraIdeal.toSubmodule_top] at this
  have htl := hB.transposedLeibniz x y z
  have h1 : B (z * x) y = 0 := (mem_annL.mp hzx_mem) y trivial
  have h2 : B x (z * y) = 0 := by
    rw [hB.skew, (mem_annL.mp hzy_mem) x trivial, neg_zero]
  rw [h1, h2, add_zero] at htl
  exact eq_zero_of_two_nsmul_eq_zero K htl

/-- **Remark 3.9 (part 2)** (`Jin_Hong_4_27__arxiv.tex:L700-706`): if `Ann_L(P) ≠ 0`, then
`Ann_A([P, P]) ≠ 0`. -/
theorem annA_derivedLie_ne_bot_of_annL_top_ne_bot {K P : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalCommRing P] [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (hne : annL B (⊤ : Submodule K P) ≠ ⊥) :
    annA K (brIdeal hB ⊤ ⊤).toSubmodule ≠ ⊥ :=
  fun hbot ↦ hne (eq_bot_iff.mpr ((annL_top_le_annA_derivedLie hB).trans hbot.le))

/-- **Remark 3.9 (part 3)** (`Jin_Hong_4_27__arxiv.tex:L700-706`): in any nontrivial Lie-nilpotent
transposed Poisson algebra `(P, ·, B)`, `Ann_A([P, P]) ≠ 0`. -/
theorem annA_derivedLie_ne_bot_of_isLieNilpotent {K P : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalCommRing P] [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    [Nontrivial P] {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (hLie : IsLieNilpotent B (⊤ : Submodule K P)) :
    annA K (brIdeal hB ⊤ ⊤).toSubmodule ≠ ⊥ := by
  classical
  refine annA_derivedLie_ne_bot_of_annL_top_ne_bot hB ?_
  have hex : ∃ m : ℕ, lieLowerCentralSeries B (⊤ : Submodule K P) m = ⊥ :=
    isLieNilpotent_iff.mp hLie
  let k := Nat.find hex
  have hk_spec : lieLowerCentralSeries B (⊤ : Submodule K P) k = ⊥ := Nat.find_spec hex
  have htop_ne : lieLowerCentralSeries B (⊤ : Submodule K P) 0 ≠ ⊥ := by
    rw [lieLowerCentralSeries_zero]
    exact top_ne_bot
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk0
    exact htop_ne (hkeq ▸ hk_spec)
  have hprev_ne : lieLowerCentralSeries B (⊤ : Submodule K P) (k - 1) ≠ ⊥ :=
    Nat.find_min hex (Nat.sub_lt hk_pos Nat.zero_lt_one)
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hprev_ne
  intro hbot
  have hv_ann : v ∈ annL B (⊤ : Submodule K P) := by
    rw [mem_annL]
    intro u _
    rw [hB.skew]
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk_pos
    have huv : B u v ∈ lieLowerCentralSeries B (⊤ : Submodule K P) k := by
      rw [← hk_eq, lieLowerCentralSeries_succ]
      exact apply_mem_bilinSpan trivial hv_mem
    rw [hk_spec] at huv
    rw [(Submodule.mem_bot K).mp huv, neg_zero]
  rw [hbot] at hv_ann
  exact hv_ne ((Submodule.mem_bot K).mp hv_ann)

end DerivedLieNilpotency

/-! ### 3. Equality of Nilpotent and Associative Nilpotent Radicals (Corollary 3.10) -/

section NilRadicalEqAssocNilRadical

variable {K P : Type*} [Field K] [NeZero (2 : K)] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

/-- For every transposed Poisson algebra `(P, ·, B)`, `Nil(P) ⊆ Nil_A(P)`. -/
theorem nilRadical_toSubmodule_le_assocNilRadical (B : P →ₗ[K] P →ₗ[K] P)
    (hB : B.IsTransposedPoissonBracket) :
    (nilRadical (LinearMap.mul K P) B).toSubmodule ≤ assocNilRadical K P := by
  rw [nilRadical_def, DialgebraIdeal.toSubmodule_sSup]
  refine sSup_le ?_
  rintro _ ⟨I, hI_nil, rfl⟩
  have hsub : IsDialgebraNilpotent (LinearMap.mul K P) B I.toSubalgebra.toSubmodule := by
    rwa [DialgebraIdeal.toSubalgebra_toSubmodule]
  have hI_assoc := ((isDialgebraNilpotent_subalgebra_iff_assoc_and_lie hB I.toSubalgebra).mp hsub).1
  rw [DialgebraIdeal.toSubalgebra_toSubmodule] at hI_assoc
  rw [assocNilRadical_def]
  exact le_sSup ⟨fun p _ hx ↦ I.mul_mem_left p hx, hI_assoc⟩

/-- **Corollary 3.10 (`\label{N=N_A}`, `Jin_Hong_4_27__arxiv.tex:L708-710`, ideal structure)**:
in a finite-dimensional Lie-nilpotent transposed Poisson algebra `(P, ·, B)`, `Nil_A(P)` is a
dialgebra ideal of `P`. -/
def assocNilRadicalIdeal [FiniteDimensional K P] {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (hLie : IsLieNilpotent B (⊤ : Submodule K P)) :
    DialgebraIdeal (LinearMap.mul K P) B :=
  mkTPIdeal hB (assocNilRadical K P)
    (fun p x hx ↦ assocNilRadical_mul_mem p x hx)
    (fun p x _ ↦ by
      have hbr_nil := isDialgebraNilpotent_derivedLieIdeal hB hLie
      have hle : (brIdeal hB ⊤ ⊤).toSubmodule ≤ assocNilRadical K P :=
        (DialgebraIdeal.le_iff_toSubmodule_le.mp
          (le_nilRadical_of_isDialgebraNilpotent hbr_nil)).trans
          (nilRadical_toSubmodule_le_assocNilRadical B hB)
      refine hle ?_
      rw [toSubmodule_brIdeal, DialgebraIdeal.toSubmodule_top]
      exact apply_mem_bilinSpan trivial trivial)

/-- Underlying submodule of `assocNilRadicalIdeal` is `assocNilRadical K P`. -/
@[simp]
theorem toSubmodule_assocNilRadicalIdeal [FiniteDimensional K P] {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (hLie : IsLieNilpotent B (⊤ : Submodule K P)) :
    (assocNilRadicalIdeal hB hLie).toSubmodule = assocNilRadical K P :=
  rfl

/-- **Corollary 3.10 (`\label{N=N_A}`, `Jin_Hong_4_27__arxiv.tex:L708-710`, part 1)**: in a
finite-dimensional Lie-nilpotent transposed Poisson algebra `(P, ·, B)`, `Nil_A(P)` is a nilpotent
ideal of `P`. -/
theorem isDialgebraNilpotent_assocNilRadical [FiniteDimensional K P] {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (hLie : IsLieNilpotent B (⊤ : Submodule K P)) :
    IsDialgebraNilpotent (LinearMap.mul K P) B (assocNilRadical K P) := by
  let I := assocNilRadicalIdeal hB hLie
  have hI_assoc : IsAssocNilpotent K I.toSubmodule := isAssocNilpotent_assocNilRadical
  have hI_lie : IsLieNilpotent B I.toSubmodule := by
    rcases isLieNilpotent_iff.mp hLie with ⟨s, hs⟩
    exact isLieNilpotent_iff.mpr ⟨s, eq_bot_iff.mpr
      ((lieLowerCentralSeries_mono B (le_top : I.toSubmodule ≤ ⊤) s).trans hs.le)⟩
  have hsub := (isDialgebraNilpotent_subalgebra_iff_assoc_and_lie hB I.toSubalgebra).mpr
    ⟨by rwa [DialgebraIdeal.toSubalgebra_toSubmodule],
     by rwa [DialgebraIdeal.toSubalgebra_toSubmodule]⟩
  rwa [DialgebraIdeal.toSubalgebra_toSubmodule, toSubmodule_assocNilRadicalIdeal] at hsub

/-- **Corollary 3.10 (`\label{N=N_A}`, `Jin_Hong_4_27__arxiv.tex:L708-710`, part 2)**: in a
finite-dimensional Lie-nilpotent transposed Poisson algebra `(P, ·, B)`, `Nil(P) = Nil_A(P)`. -/
theorem nilRadical_toSubmodule_eq_assocNilRadical [FiniteDimensional K P] {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (hLie : IsLieNilpotent B (⊤ : Submodule K P)) :
    (nilRadical (LinearMap.mul K P) B).toSubmodule = assocNilRadical K P := by
  refine le_antisymm (nilRadical_toSubmodule_le_assocNilRadical B hB) ?_
  have hnil : IsDialgebraNilpotent (LinearMap.mul K P) B
      (assocNilRadicalIdeal hB hLie).toSubmodule :=
    isDialgebraNilpotent_assocNilRadical hB hLie
  exact DialgebraIdeal.le_iff_toSubmodule_le.mp (le_nilRadical_of_isDialgebraNilpotent hnil)

end NilRadicalEqAssocNilRadical

end Papers.arxiv_2604_25586
