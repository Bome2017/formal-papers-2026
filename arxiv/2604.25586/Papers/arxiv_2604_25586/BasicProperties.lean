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

public import Papers.arxiv_2604_25586.SeriesDefs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Basic Properties, Ideals, and Idempotents of Transposed Poisson Algebras

This module formalizes Section 2 of Jin and Hong (`arXiv:2604.25586v2`), establishing
supersolvability of finite-dimensional nilpotent dialgebras, the simplified lower central series
identity, ideal preservation of series/brackets/annihilators/Engel subspaces, and idempotent
identities connecting transposed Poisson algebras to multiplicative Hom-Lie algebras.

## Main declarations

- `Papers.«arxiv-2604.25586».isSupersolvable_of_isDialgebraNilpotent`: finite-dimensional
  nilpotent dialgebras (and transposed Poisson algebras) are supersolvable.
- `Papers.«arxiv-2604.25586».lowerCentralSeries_succ_eq`: `A^(k+1) = A · A^k + [A, A^k]`.
- `Papers.«arxiv-2604.25586».lowerCentralSeriesIdeal`, `derivedSeriesIdeal`, `brIdeal`,
  `annihilatorIdeal`, `annLIdeal`, `engelAIdeal`: distinguished ideals of transposed Poisson
  algebras.
- `Papers.«arxiv-2604.25586».idempotent_mul_br`, `isHalfDerivation_leftMulOp`,
  `isMultiplicativeHomLieAlgebra_idempotent`, `leftMulOp_comp_leftBrOp_idempotent`: idempotent
  identities and multiplicative Hom-Lie structure.

## Source correspondence

From `Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v2`, §2):
- Proposition `\label{nil-supersol}` (L357–359): `isSupersolvable_of_isDialgebraNilpotent`.
- Proposition `\label{nildefi1}` (L391–393): `lowerCentralSeries_succ_eq`.
- Proposition `\label{idealpro1}` (L431–433): `lowerCentralSeriesIdeal`, `derivedSeriesIdeal`.
- Proposition `\label{idealpro2}` (L452–454): `brIdeal`.
- Remark `\label{Ann_L}` (L497–499): `annihilatorIdeal`.
- Proposition `\label{idealpro3}` (L501–503, repaired): `annLIdeal` (ideal hypothesis) and
  `engelAIdeal`.
- Proposition `\label{idempotentlpro}` (L519–521): `idempotent_mul_br`.
- Remark `\label{Pehomomorphism}` (L535–537): `isHalfDerivation_leftMulOp`, `idempotent_mul_br`.
- Corollary (L547–549): `isMultiplicativeHomLieAlgebra_idempotent`.
- Corollary `\label{idempotentcor}` (L552–554): `leftMulOp_comp_leftBrOp_idempotent`,
  `leftBrOp_comp_leftMulOp_idempotent`.

## Formalization notes

Proposition `\label{idealpro3}` (L501–503) states that `Ann_L(B)` is an ideal for any subalgebra
`B`; this requires `B` to be an ideal (counterexample in `Counterexamples.lean`). The
assertion that `E_P^A(a)` is an ideal holds unconditionally for all `a ∈ P`.
-/

@[expose] public section

namespace Papers.arxiv_2604_25586

/-! ### 1. Series Monotonicity, Quotients, and Supersolvability -/

section DialgebraSeriesLemmas

variable {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]

/-- Monotonicity of `derivedSeries` in the initial submodule. -/
theorem derivedSeries_mono {M B : P →ₗ[K] P →ₗ[K] P} {U V : Submodule K P} (h : U ≤ V) :
    ∀ n : ℕ, derivedSeries M B U n ≤ derivedSeries M B V n
  | 0 => by simpa only [derivedSeries_zero] using h
  | n + 1 => by
      rw [derivedSeries_succ, derivedSeries_succ]
      exact sup_le_sup (bilinSpan_mono (derivedSeries_mono h n) (derivedSeries_mono h n))
        (bilinSpan_mono (derivedSeries_mono h n) (derivedSeries_mono h n))

/-- Monotonicity of `lowerCentralSeries` in the initial submodule. -/
theorem lowerCentralSeries_mono {M B : P →ₗ[K] P →ₗ[K] P} {U V : Submodule K P} (h : U ≤ V) :
    ∀ n : ℕ, lowerCentralSeries M B U n ≤ lowerCentralSeries M B V n
  | 0 => by simpa only [lowerCentralSeries_zero] using h
  | n + 1 => by
      rw [lowerCentralSeries_succ, lowerCentralSeries_succ]
      exact iSup_mono fun i : Fin (n + 1) ↦
        sup_le_sup
          (bilinSpan_mono (lowerCentralSeries_mono h i.val)
            (lowerCentralSeries_mono h (n - i.val)))
          (bilinSpan_mono (lowerCentralSeries_mono h i.val)
            (lowerCentralSeries_mono h (n - i.val)))

/-- For a dialgebra subalgebra `A`, `lowerCentralSeries M B A.toSubmodule` is antitone. -/
theorem lowerCentralSeries_antitone {M B : P →ₗ[K] P →ₗ[K] P} (A : DialgebraSubalgebra M B) :
    Antitone (lowerCentralSeries M B A.toSubmodule) := by
  have hstep : ∀ n : ℕ,
      lowerCentralSeries M B A.toSubmodule (n + 1) ≤ lowerCentralSeries M B A.toSubmodule n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · rw [lowerCentralSeries_one, lowerCentralSeries_zero]
        refine sup_le ?_ ?_
        · exact bilinSpan_le_iff.mpr fun _ hu _ hv ↦ A.mul_mem hu hv
        · exact bilinSpan_le_iff.mpr fun _ hu _ hv ↦ A.br_mem hu hv
      · rw [lowerCentralSeries_succ, lowerCentralSeries_succ]
        refine iSup_le fun i ↦ ?_
        by_cases hi : i.val = 0
        · have hle : lowerCentralSeries M B A.toSubmodule (m + 1) ≤
              lowerCentralSeries M B A.toSubmodule m := ih m (Nat.lt_succ_self m)
          refine le_iSup_of_le ⟨0, Nat.zero_lt_succ m⟩ ?_
          simp only [hi, Nat.sub_zero]
          exact sup_le_sup (bilinSpan_mono le_rfl hle) (bilinSpan_mono le_rfl hle)
        · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi
          have hi1 : i.val - 1 < m + 1 := by omega
          have hle : lowerCentralSeries M B A.toSubmodule i.val ≤
              lowerCentralSeries M B A.toSubmodule (i.val - 1) := by
            have := ih (i.val - 1) (by omega)
            rwa [Nat.sub_add_cancel hipos] at this
          refine le_iSup_of_le ⟨i.val - 1, hi1⟩ ?_
          have hsub : m + 1 - i.val = m - (i.val - 1) := by omega
          rw [hsub]
          exact sup_le_sup (bilinSpan_mono hle le_rfl) (bilinSpan_mono hle le_rfl)
  exact antitone_nat_of_succ_le hstep

/-- Every term of `lowerCentralSeries` of a subalgebra `A` is contained in `A`. -/
theorem lowerCentralSeries_le_self {M B : P →ₗ[K] P →ₗ[K] P} (A : DialgebraSubalgebra M B)
    (n : ℕ) : lowerCentralSeries M B A.toSubmodule n ≤ A.toSubmodule := by
  simpa only [lowerCentralSeries_zero] using lowerCentralSeries_antitone A (Nat.zero_le n)

/-- Every term of `derivedSeries` is contained in the corresponding term of `lowerCentralSeries`
for a dialgebra subalgebra `A`. -/
theorem derivedSeries_le_lowerCentralSeries {M B : P →ₗ[K] P →ₗ[K] P}
    (A : DialgebraSubalgebra M B) :
    ∀ n : ℕ, derivedSeries M B A.toSubmodule n ≤ lowerCentralSeries M B A.toSubmodule n
  | 0 => by rw [derivedSeries_zero, lowerCentralSeries_zero]
  | n + 1 => by
      rw [derivedSeries_succ, lowerCentralSeries_succ]
      refine le_iSup_of_le ⟨n, Nat.lt_succ_self n⟩ ?_
      have h1 := derivedSeries_le_lowerCentralSeries A n
      have h2 : derivedSeries M B A.toSubmodule n ≤
          lowerCentralSeries M B A.toSubmodule (n - n) := by
        rw [Nat.sub_self, lowerCentralSeries_zero]
        exact h1.trans (lowerCentralSeries_le_self A n)
      exact sup_le_sup (bilinSpan_mono h1 h2) (bilinSpan_mono h1 h2)

/-- Every nilpotent dialgebra subalgebra is solvable. -/
theorem isDialgebraSolvable_of_isDialgebraNilpotent {M B : P →ₗ[K] P →ₗ[K] P}
    {A : DialgebraSubalgebra M B} (h : IsDialgebraNilpotent M B A.toSubmodule) :
    IsDialgebraSolvable M B A.toSubmodule := by
  rw [isDialgebraNilpotent_iff] at h
  rw [isDialgebraSolvable_iff]
  rcases h with ⟨m, hm⟩
  exact ⟨m, eq_bot_iff.mpr ((derivedSeries_le_lowerCentralSeries A m).trans hm.le)⟩

/-- Image of `bilinSpan` under a surjective linear map intertwining bilinear maps. -/
theorem map_bilinSpan_of_intertwine {Q : Type*} [AddCommGroup Q] [Module K Q]
    (φ : P →ₗ[K] Q) (f : P →ₗ[K] P →ₗ[K] P) (g : Q →ₗ[K] Q →ₗ[K] Q)
    (hfg : ∀ x y : P, g (φ x) (φ y) = φ (f x y)) (U V : Submodule K P) :
    (bilinSpan f U V).map φ = bilinSpan g (U.map φ) (V.map φ) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, bilinSpan_le_iff]
    intro u hu v hv
    rw [Submodule.mem_comap, ← hfg u v]
    exact apply_mem_bilinSpan (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hv)
  · rw [bilinSpan_le_iff]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [hfg u v]
    exact Submodule.mem_map_of_mem (apply_mem_bilinSpan hu hv)

/-- Image of `lowerCentralSeries M B ⊤ n` under `QuotientDialgebra.mkQ I`. -/
theorem map_lowerCentralSeries_quotientMk {M B : P →ₗ[K] P →ₗ[K] P} (I : DialgebraIdeal M B) :
    ∀ n : ℕ,
      (lowerCentralSeries M B ⊤ n).map (QuotientDialgebra.mkQ I) =
        lowerCentralSeries (QuotientDialgebra.mul I) (QuotientDialgebra.br I) ⊤ n
  | 0 => by
      simp only [lowerCentralSeries_zero]
      exact (Submodule.map_top (QuotientDialgebra.mkQ I)).trans
        (LinearMap.range_eq_top.mpr (QuotientDialgebra.mkQ_surjective I))
  | n + 1 => by
      rw [lowerCentralSeries_succ, lowerCentralSeries_succ, Submodule.map_iSup]
      refine iSup_congr fun i ↦ ?_
      rw [Submodule.map_sup,
        map_bilinSpan_of_intertwine (QuotientDialgebra.mkQ I) M (QuotientDialgebra.mul I)
          (QuotientDialgebra.mul_mkQ I),
        map_bilinSpan_of_intertwine (QuotientDialgebra.mkQ I) B (QuotientDialgebra.br I)
          (QuotientDialgebra.br_mkQ I),
        map_lowerCentralSeries_quotientMk I i.val,
        map_lowerCentralSeries_quotientMk I (n - i.val)]

/-- Any quotient of a nilpotent dialgebra is nilpotent. -/
theorem isDialgebraNilpotent_quotient {M B : P →ₗ[K] P →ₗ[K] P} (I : DialgebraIdeal M B)
    (h : IsDialgebraNilpotent M B (⊤ : Submodule K P)) :
    IsDialgebraNilpotent (QuotientDialgebra.mul I) (QuotientDialgebra.br I) ⊤ := by
  rw [isDialgebraNilpotent_iff] at h ⊢
  rcases h with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [← map_lowerCentralSeries_quotientMk I m, hm, Submodule.map_bot]

end DialgebraSeriesLemmas

section Supersolvable

/-- **Proposition `nil-supersol` (generalized to any field and any dialgebra)**: every
finite-dimensional nilpotent dialgebra over a field `K` is supersolvable. -/
theorem isSupersolvable_of_isDialgebraNilpotent {K : Type*} [Field K] :
    ∀ (n : ℕ) {P : Type*} [AddCommGroup P] [Module K P] [FiniteDimensional K P]
      {M B : P →ₗ[K] P →ₗ[K] P},
      Module.finrank K P = n →
      IsDialgebraNilpotent M B (⊤ : Submodule K P) →
      IsSupersolvable M B
  | 0, P, _, _, _, M, B, hdim, _ => by
      rw [isSupersolvable_def]
      refine ⟨fun _ ↦ ⊥, rfl, ?_, fun i j hij ↦ by omega, fun i ↦ ?_⟩
      · have hsub : Subsingleton P := Module.finrank_zero_iff.mp hdim
        ext x
        simp [Subsingleton.elim x 0]
      · have hi : i.val = 0 := by omega
        rw [hi, DialgebraIdeal.toSubmodule_bot, finrank_bot]
  | n + 1, P, _, _, _, M, B, hdim, hnil => by
      classical
      have hnt : Nontrivial P :=
        Module.nontrivial_of_finrank_pos (R := K) (by omega)
      have htop_ne : lowerCentralSeries M B (⊤ : Submodule K P) 0 ≠ ⊥ := by
        rw [lowerCentralSeries_zero]
        intro hbot
        obtain ⟨x, hx⟩ := exists_ne (0 : P)
        have : x ∈ (⊥ : Submodule K P) := hbot ▸ trivial
        exact hx ((Submodule.mem_bot K).mp this)
      have hnil' : ∃ m, lowerCentralSeries M B (⊤ : Submodule K P) m = ⊥ :=
        isDialgebraNilpotent_iff.mp hnil
      let k := Nat.find hnil'
      have hk0 : lowerCentralSeries M B (⊤ : Submodule K P) k = ⊥ := Nat.find_spec hnil'
      have hk_pos : 0 < k := by
        by_contra hk
        have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk
        exact htop_ne (hkeq ▸ hk0)
      have hkm_ne : lowerCentralSeries M B (⊤ : Submodule K P) (k - 1) ≠ ⊥ :=
        Nat.find_min hnil' (Nat.sub_lt hk_pos Nat.zero_lt_one)
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkm_ne
      have hv_ann : ∀ p : P, M p v = 0 ∧ M v p = 0 ∧ B p v = 0 ∧ B v p = 0 := by
        intro p
        have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk_pos
        have hleft : ∀ x ∈ lowerCentralSeries M B ⊤ (k - 1),
            M p x ∈ lowerCentralSeries M B ⊤ k ∧ B p x ∈ lowerCentralSeries M B ⊤ k := by
          intro x hx
          rw [← hk_eq, lowerCentralSeries_succ]
          have h0 : bilinSpan M (lowerCentralSeries M B ⊤ 0)
                (lowerCentralSeries M B ⊤ (k - 1 - 0)) ⊔
              bilinSpan B (lowerCentralSeries M B ⊤ 0)
                (lowerCentralSeries M B ⊤ (k - 1 - 0)) ≤
              ⨆ i : Fin ((k - 1) + 1),
                (bilinSpan M (lowerCentralSeries M B ⊤ i.val)
                    (lowerCentralSeries M B ⊤ (k - 1 - i.val)) ⊔
                  bilinSpan B (lowerCentralSeries M B ⊤ i.val)
                    (lowerCentralSeries M B ⊤ (k - 1 - i.val))) :=
            le_iSup_of_le (⟨0, Nat.zero_lt_succ (k - 1)⟩ : Fin ((k - 1) + 1)) le_rfl
          simp only [Nat.sub_zero, lowerCentralSeries_zero] at h0
          exact ⟨h0 (Submodule.mem_sup_left (apply_mem_bilinSpan trivial hx)),
            h0 (Submodule.mem_sup_right (apply_mem_bilinSpan trivial hx))⟩
        have hright : ∀ x ∈ lowerCentralSeries M B ⊤ (k - 1),
            M x p ∈ lowerCentralSeries M B ⊤ k ∧ B x p ∈ lowerCentralSeries M B ⊤ k := by
          intro x hx
          rw [← hk_eq, lowerCentralSeries_succ]
          have hm : bilinSpan M (lowerCentralSeries M B ⊤ (k - 1))
                (lowerCentralSeries M B ⊤ (k - 1 - (k - 1))) ⊔
              bilinSpan B (lowerCentralSeries M B ⊤ (k - 1))
                (lowerCentralSeries M B ⊤ (k - 1 - (k - 1))) ≤
              ⨆ i : Fin ((k - 1) + 1),
                (bilinSpan M (lowerCentralSeries M B ⊤ i.val)
                    (lowerCentralSeries M B ⊤ (k - 1 - i.val)) ⊔
                  bilinSpan B (lowerCentralSeries M B ⊤ i.val)
                    (lowerCentralSeries M B ⊤ (k - 1 - i.val))) :=
            le_iSup_of_le (⟨k - 1, Nat.lt_succ_self (k - 1)⟩ : Fin ((k - 1) + 1)) le_rfl
          simp only [Nat.sub_self, lowerCentralSeries_zero] at hm
          exact ⟨hm (Submodule.mem_sup_left (apply_mem_bilinSpan hx trivial)),
            hm (Submodule.mem_sup_right (apply_mem_bilinSpan hx trivial))⟩
        have hl := hleft v hv_mem
        have hr := hright v hv_mem
        rw [hk0, Submodule.mem_bot K, Submodule.mem_bot K] at hl hr
        exact ⟨hl.1, hr.1, hl.2, hr.2⟩
      let I : DialgebraIdeal M B :=
        { toSubmodule := K ∙ v
          mul_mem_left' := fun p {x} hx ↦ by
            rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
            rw [map_smul, (hv_ann p).1, smul_zero]
            exact Submodule.zero_mem _
          mul_mem_right' := fun {x} p hx ↦ by
            rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
            rw [map_smul, LinearMap.smul_apply, (hv_ann p).2.1, smul_zero]
            exact Submodule.zero_mem _
          br_mem_left' := fun p {x} hx ↦ by
            rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
            rw [map_smul, (hv_ann p).2.2.1, smul_zero]
            exact Submodule.zero_mem _
          br_mem_right' := fun {x} p hx ↦ by
            rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
            rw [map_smul, LinearMap.smul_apply, (hv_ann p).2.2.2, smul_zero]
            exact Submodule.zero_mem _ }
      have hI_dim : Module.finrank K ↥I.toSubmodule = 1 := finrank_span_singleton hv_ne
      have hQ_equiv : QuotientDialgebra I ≃ₗ[K] (P ⧸ I.toSubmodule) :=
        QuotientDialgebra.toSubmoduleQuotientEquiv I
      have hQ_fd : FiniteDimensional K (QuotientDialgebra I) :=
        LinearEquiv.finiteDimensional hQ_equiv.symm
      have hQ_dim : Module.finrank K (QuotientDialgebra I) = n := by
        have hadd := Submodule.finrank_quotient_add_finrank I.toSubmodule
        rw [hdim, hI_dim, ← LinearEquiv.finrank_eq hQ_equiv] at hadd
        omega
      have hQ_nil : IsDialgebraNilpotent (QuotientDialgebra.mul I) (QuotientDialgebra.br I) ⊤ :=
        isDialgebraNilpotent_quotient I hnil
      have hQ_ss := isSupersolvable_of_isDialgebraNilpotent n hQ_dim hQ_nil
      rw [isSupersolvable_def] at hQ_ss ⊢
      obtain ⟨g, hg0, hglast, hgmono, hgdim⟩ := hQ_ss
      let f : Fin (Module.finrank K P + 1) → DialgebraIdeal M B := fun i ↦
        if hi : i.val = 0 then ⊥
        else QuotientDialgebra.comapIdeal I (g ⟨i.val - 1, by omega⟩)
      have hf_zero : ∀ i : Fin (Module.finrank K P + 1), i.val = 0 → f i = ⊥ := fun i hi ↦
        dite_eq_left hi
      have hf_pos : ∀ (i : Fin (Module.finrank K P + 1)) (hi : i.val ≠ 0),
          f i = QuotientDialgebra.comapIdeal I (g ⟨i.val - 1, by omega⟩) := fun i hi ↦
        dite_eq_right hi
      have hf_dim : ∀ i : Fin (Module.finrank K P + 1),
          Module.finrank K ↥(f i).toSubmodule = i.val := by
        intro i
        by_cases hi : i.val = 0
        · rw [hf_zero i hi, hi, DialgebraIdeal.toSubmodule_bot, finrank_bot]
        · rw [hf_pos i hi]
          let J := g ⟨i.val - 1, by omega⟩
          have hsub : (QuotientDialgebra.comapIdeal I J).toSubmodule =
              J.toSubmodule.comap (QuotientDialgebra.mkQ I) := by
            ext x
            simp [DialgebraIdeal.mem_toSubmodule]
          rw [hsub]
          let φ : ↥(J.toSubmodule.comap (QuotientDialgebra.mkQ I)) →ₗ[K] ↥J.toSubmodule :=
            LinearMap.restrict (QuotientDialgebra.mkQ I) fun _ hx ↦ hx
          have hφ_surj : Function.Surjective φ := by
            rintro ⟨q, hq⟩
            obtain ⟨x, rfl⟩ := QuotientDialgebra.mkQ_surjective I q
            exact ⟨⟨x, hq⟩, rfl⟩
          have hker : LinearMap.ker φ = I.toSubmodule.comap
              (J.toSubmodule.comap (QuotientDialgebra.mkQ I)).subtype := by
            ext ⟨x, hx⟩
            simp [φ, Subtype.ext_iff]
          have hker_dim : Module.finrank K ↥(LinearMap.ker φ) = 1 := by
            have hle : I.toSubmodule ≤ J.toSubmodule.comap (QuotientDialgebra.mkQ I) := by
              intro x hx
              change QuotientDialgebra.mkQ I x ∈ J
              rw [QuotientDialgebra.mkQ_eq_zero_iff.mpr hx]
              exact J.zero_mem
            rw [hker]
            have heq : Module.finrank K
                ↥(I.toSubmodule.comap (J.toSubmodule.comap (QuotientDialgebra.mkQ I)).subtype) =
                Module.finrank K ↥I.toSubmodule :=
              LinearEquiv.finrank_eq
                { toFun := fun x ↦ ⟨x.1.1, x.2⟩
                  invFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, x.2⟩
                  map_add' := fun _ _ ↦ rfl
                  map_smul' := fun _ _ ↦ rfl
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
            rw [heq, hI_dim]
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          have hJdim : Module.finrank K ↥J.toSubmodule = i.val - 1 :=
            hgdim ⟨i.val - 1, by omega⟩
          rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, hker_dim, hJdim] at hrn
          omega
      refine ⟨f, ?_, ?_, ?_, hf_dim⟩
      · exact hf_zero 0 rfl
      · have hlast_ne : (Fin.last (Module.finrank K P)).val ≠ 0 := by
          simp [hdim]
        rw [hf_pos (Fin.last (Module.finrank K P)) hlast_ne]
        have hidx : (⟨(Fin.last (Module.finrank K P)).val - 1, by omega⟩ :
            Fin (Module.finrank K (QuotientDialgebra I) + 1)) = Fin.last _ := by
          ext
          simp [hdim, hQ_dim]
        rw [hidx, hglast]
        ext x
        simp
      · intro i j hij
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := by omega
          rw [hf_zero i hi]
          refine bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_
          have hdimj := hf_dim j
          rw [hbot, DialgebraIdeal.toSubmodule_bot, finrank_bot] at hdimj
          omega
        · have hj : j.val ≠ 0 := by omega
          rw [hf_pos i hi, hf_pos j hj]
          have hlt : g ⟨i.val - 1, by omega⟩ < g ⟨j.val - 1, by omega⟩ :=
            hgmono (show (⟨i.val - 1, by omega⟩ : Fin _) < ⟨j.val - 1, by omega⟩ by
              change i.val - 1 < j.val - 1
              omega)
          refine lt_of_le_of_ne (fun x hx ↦ ?_) fun heq ↦ hlt.ne ?_
          · exact QuotientDialgebra.mem_comapIdeal.mpr
              (hlt.le (QuotientDialgebra.mem_comapIdeal.mp hx))
          · ext q
            obtain ⟨x, rfl⟩ := QuotientDialgebra.mkQ_surjective I q
            have := congr_arg (fun S ↦ x ∈ S) heq
            simpa using this

/-- **Proposition 2.3 (`\label{nil-supersol}`, `Jin_Hong_4_27__arxiv.tex:L357-359`)**: every
finite-dimensional nilpotent dialgebra (in particular, every finite-dimensional nilpotent
transposed Poisson algebra) over a field `K` is supersolvable. -/
theorem isSupersolvable_of_nilpotent {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
    [FiniteDimensional K P] {M B : P →ₗ[K] P →ₗ[K] P}
    (hnil : IsDialgebraNilpotent M B (⊤ : Submodule K P)) :
    IsSupersolvable M B :=
  isSupersolvable_of_isDialgebraNilpotent (Module.finrank K P) rfl hnil

end Supersolvable

/-! ### 2. Lower Central Series Simplification and Ideal Preservation (§2.1) -/

section TransposedPoissonIdeals

variable {K P : Type*} [Field K] [NeZero (2 : K)] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

omit [IsScalarTower K P P] [SMulCommClass K P P] in
private lemma inv_two_smul_mem {U : Submodule K P} {x : P} (hx : (2 : ℕ) • x ∈ U) : x ∈ U := by
  have h2 : (2 : K) • x ∈ U := by
    rwa [← Nat.cast_ofNat (n := 2) (R := K), Nat.cast_smul_eq_nsmul]
  have hne : (2 : K) ≠ 0 := NeZero.ne 2
  have := U.smul_mem (2 : K)⁻¹ h2
  rwa [inv_smul_smul₀ hne] at this

omit [IsScalarTower K P P] [SMulCommClass K P P] in
private lemma mul_br_mem_of_transposed {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) {U : Submodule K P} {x y z : P}
    (h1 : B (z * x) y ∈ U) (h2 : B x (z * y) ∈ U) : z * B x y ∈ U := by
  refine inv_two_smul_mem ?_
  rw [hB.transposedLeibniz]
  exact U.add_mem h1 h2

omit [NeZero (2 : K)] [IsScalarTower K P P] [SMulCommClass K P P] in
private lemma br_mul_left_mem_of_transposed {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) {U : Submodule K P} {x y z : P}
    (h1 : z * B x y ∈ U) (h2 : B x (z * y) ∈ U) : B (z * x) y ∈ U := by
  have heq : B (z * x) y = (2 : ℕ) • (z * B x y) - B x (z * y) := by
    have htl := hB.transposedLeibniz x y z
    exact eq_sub_of_add_eq htl.symm
  rw [heq]
  exact U.sub_mem (U.nsmul_mem h1 2) h2

omit [NeZero (2 : K)] in
/-- Construct a `DialgebraIdeal` of a transposed Poisson algebra from left closure alone, using
commutativity of `·` and skew-symmetry of `B`. -/
def mkTPIdeal {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (U : Submodule K P)
    (hmul : ∀ p : P, ∀ x ∈ U, p * x ∈ U)
    (hbr : ∀ p : P, ∀ x ∈ U, B p x ∈ U) :
    DialgebraIdeal (LinearMap.mul K P) B where
  toSubmodule := U
  mul_mem_left' p {_} hx := hmul p _ hx
  mul_mem_right' {x} p hx := by
    change x * p ∈ U
    rw [mul_comm]
    exact hmul p x hx
  br_mem_left' p {_} hx := hbr p _ hx
  br_mem_right' {x} p hx := by
    change B x p ∈ U
    rw [hB.skew]
    exact U.neg_mem (hbr p x hx)

/-- **Proposition `nildefi1`** (L391–393): for any subalgebra `A` of a transposed Poisson algebra
`(P, ·, B)` over a field of characteristic `≠ 2`, `A^(k+1) = A · A^k + [A, A^k]`. -/
theorem lowerCentralSeries_succ_eq {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (A : DialgebraSubalgebra (LinearMap.mul K P) B) (k : ℕ) :
    lowerCentralSeries (LinearMap.mul K P) B A.toSubmodule (k + 1) =
      bilinSpan (LinearMap.mul K P) A.toSubmodule
          (lowerCentralSeries (LinearMap.mul K P) B A.toSubmodule k) ⊔
        bilinSpan B A.toSubmodule
          (lowerCentralSeries (LinearMap.mul K P) B A.toSubmodule k) := by
  let L := lowerCentralSeries (LinearMap.mul K P) B A.toSubmodule
  change L (k + 1) = bilinSpan (LinearMap.mul K P) A.toSubmodule (L k) ⊔
    bilinSpan B A.toSubmodule (L k)
  refine le_antisymm ?_ ?_
  · induction k using Nat.strong_induction_on with
    | ind k ih =>
      rw [show L (k + 1) = ⨆ i : Fin (k + 1),
        (bilinSpan (LinearMap.mul K P) (L i.val) (L (k - i.val)) ⊔
          bilinSpan B (L i.val) (L (k - i.val))) from lowerCentralSeries_succ _ _ _ _]
      refine iSup_le fun ⟨i, hi⟩ ↦ ?_
      have hinner : ∀ j ≤ k,
          bilinSpan (LinearMap.mul K P) (L j) (L (k - j)) ⊔
            bilinSpan B (L j) (L (k - j)) ≤
          bilinSpan (LinearMap.mul K P) A.toSubmodule (L k) ⊔
            bilinSpan B A.toSubmodule (L k) := by
        intro j hj
        induction j with
        | zero =>
          simp only [Nat.sub_zero, L, lowerCentralSeries_zero]
          exact le_rfl
        | succ m ihm =>
          have hm_lt : m < k := by omega
          have hihm : L (m + 1) ≤ bilinSpan (LinearMap.mul K P) A.toSubmodule (L m) ⊔
              bilinSpan B A.toSubmodule (L m) := ih m hm_lt
          have hL_step : ∀ r s : ℕ,
              bilinSpan (LinearMap.mul K P) (L r) (L s) ⊔ bilinSpan B (L r) (L s) ≤
                L (r + s + 1) := by
            intro r s
            rw [show L (r + s + 1) = ⨆ i : Fin (r + s + 1),
              (bilinSpan (LinearMap.mul K P) (L i.val) (L (r + s - i.val)) ⊔
                bilinSpan B (L i.val) (L (r + s - i.val))) from lowerCentralSeries_succ _ _ _ _]
            refine le_iSup_of_le (⟨r, by omega⟩ : Fin (r + s + 1)) ?_
            have hsub : r + s - r = s := Nat.add_sub_cancel_left r s
            rw [hsub]
          have hprev := ihm (Nat.le_of_succ_le hj)
          have hsub_eq : k - (m + 1) + m + 1 = k := by omega
          have hsub_eq' : m + (k - (m + 1)) + 1 = k := by omega
          have hsub_km : 0 + (k - (m + 1)) + 1 = k - m := by omega
          set T := bilinSpan (LinearMap.mul K P) A.toSubmodule (L k) ⊔
            bilinSpan B A.toSubmodule (L k)
          refine sup_le ?_ ?_
          · refine (bilinSpan_mono hihm le_rfl).trans ?_
            rw [bilinSpan_sup_left]
            refine sup_le ?_ ?_
            · rw [bilinSpan_le_iff]
              intro u hu v hv
              refine bilinSpan_induction (motive := fun y ↦ y * v ∈ T) hu ?_ (by simp)
                (fun x y hx hy ↦ add_mul x y v ▸ T.add_mem hx hy)
                (fun c x hx ↦ smul_mul_assoc c x v ▸ T.smul_mem c hx)
              intro a ha w hw
              change (a * w) * v ∈ T
              rw [mul_assoc]
              have hwv : w * v ∈ L k := by
                rw [← hsub_eq']
                exact (hL_step m (k - (m + 1)))
                  (Submodule.mem_sup_left (apply_mem_bilinSpan hw hv))
              exact Submodule.mem_sup_left (apply_mem_bilinSpan ha hwv)
            · rw [bilinSpan_le_iff]
              intro u hu v hv
              refine bilinSpan_induction (motive := fun y ↦ y * v ∈ T) hu ?_ (by simp)
                (fun x y hx hy ↦ add_mul x y v ▸ T.add_mem hx hy)
                (fun c x hx ↦ smul_mul_assoc c x v ▸ T.smul_mem c hx)
              intro a ha w hw
              change B a w * v ∈ T
              rw [mul_comm]
              refine mul_br_mem_of_transposed hB ?_ ?_
              · have hva : v * a ∈ L (k - m) := by
                  rw [← hsub_km, mul_comm]
                  have ha0 : a ∈ L 0 := by simpa [L] using ha
                  exact (hL_step 0 (k - (m + 1)))
                    (Submodule.mem_sup_left (apply_mem_bilinSpan ha0 hv))
                rw [hB.skew]
                exact T.neg_mem (hprev (Submodule.mem_sup_right (apply_mem_bilinSpan hw hva)))
              · have hvw : v * w ∈ L k := by
                  rw [← hsub_eq]
                  exact (hL_step (k - (m + 1)) m)
                    (Submodule.mem_sup_left (apply_mem_bilinSpan hv hw))
                exact Submodule.mem_sup_right (apply_mem_bilinSpan ha hvw)
          · refine (bilinSpan_mono hihm le_rfl).trans ?_
            rw [bilinSpan_sup_left]
            refine sup_le ?_ ?_
            · rw [bilinSpan_le_iff]
              intro u hu v hv
              refine bilinSpan_induction (motive := fun y ↦ B y v ∈ T) hu ?_ (by simp)
                (fun x y hx hy ↦ by
                  rw [map_add, LinearMap.add_apply]
                  exact T.add_mem hx hy)
                (fun c x hx ↦ by
                  rw [map_smul, LinearMap.smul_apply]
                  exact T.smul_mem c hx)
              intro a ha w hw
              change B (a * w) v ∈ T
              refine br_mul_left_mem_of_transposed hB ?_ ?_
              · have hbwv : B w v ∈ L k := by
                  rw [← hsub_eq']
                  exact (hL_step m (k - (m + 1)))
                    (Submodule.mem_sup_right (apply_mem_bilinSpan hw hv))
                exact Submodule.mem_sup_left (apply_mem_bilinSpan ha hbwv)
              · have hav : a * v ∈ L (k - m) := by
                  rw [← hsub_km]
                  have ha0 : a ∈ L 0 := by simpa [L] using ha
                  exact (hL_step 0 (k - (m + 1)))
                    (Submodule.mem_sup_left (apply_mem_bilinSpan ha0 hv))
                exact hprev (Submodule.mem_sup_right (apply_mem_bilinSpan hw hav))
            · rw [bilinSpan_le_iff]
              intro u hu v hv
              refine bilinSpan_induction (motive := fun y ↦ B y v ∈ T) hu ?_ (by simp)
                (fun x y hx hy ↦ by
                  rw [map_add, LinearMap.add_apply]
                  exact T.add_mem hx hy)
                (fun c x hx ↦ by
                  rw [map_smul, LinearMap.smul_apply]
                  exact T.smul_mem c hx)
              intro a ha w hw
              have hjac : B (B a w) v = B a (B w v) - B w (B a v) := by
                have h1 := hB.jacobi a w v
                have h2 : B v (B a w) = -B (B a w) v := hB.skew v (B a w)
                have h3 : B w (B v a) = -B w (B a v) := by rw [hB.skew v a, map_neg]
                rw [h2, h3] at h1
                exact eq_of_sub_eq_zero (by
                  calc B (B a w) v - (B a (B w v) - B w (B a v))
                      = -(B a (B w v) + -B w (B a v) + -B (B a w) v) := by abel
                    _ = 0 := by rw [h1, neg_zero])
              rw [hjac]
              have hbwv : B w v ∈ L k := by
                rw [← hsub_eq']
                exact (hL_step m (k - (m + 1)))
                  (Submodule.mem_sup_right (apply_mem_bilinSpan hw hv))
              have hbav : B a v ∈ L (k - m) := by
                rw [← hsub_km]
                have ha0 : a ∈ L 0 := by simpa [L] using ha
                exact (hL_step 0 (k - (m + 1)))
                  (Submodule.mem_sup_right (apply_mem_bilinSpan ha0 hv))
              exact T.sub_mem (Submodule.mem_sup_right (apply_mem_bilinSpan ha hbwv))
                (hprev (Submodule.mem_sup_right (apply_mem_bilinSpan hw hbav)))
      exact hinner i (Nat.le_of_lt_succ hi)
  · rw [show L (k + 1) = ⨆ i : Fin (k + 1),
      (bilinSpan (LinearMap.mul K P) (L i.val) (L (k - i.val)) ⊔
        bilinSpan B (L i.val) (L (k - i.val))) from lowerCentralSeries_succ _ _ _ _]
    refine le_iSup_of_le (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ?_
    simp [L]

/-- **Proposition `idealpro2`** (L452–454): if `I` and `J` are ideals of a transposed Poisson
algebra `(P, ·, B)`, then `[I, J]` is an ideal of `P`. -/
def brIdeal {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (I J : DialgebraIdeal (LinearMap.mul K P) B) : DialgebraIdeal (LinearMap.mul K P) B :=
  mkTPIdeal hB (bilinSpan B I.toSubmodule J.toSubmodule)
    (fun p x hx ↦ by
      refine bilinSpan_induction (motive := fun y ↦ p * y ∈ bilinSpan B I.toSubmodule J.toSubmodule)
        hx ?_ (by simp)
        (fun a b ha hb ↦ mul_add p a b ▸ Submodule.add_mem _ ha hb)
        (fun c a ha ↦ mul_smul_comm c p a ▸ Submodule.smul_mem _ c ha)
      intro a ha b hb
      exact mul_br_mem_of_transposed hB
        (apply_mem_bilinSpan (I.mul_mem_left p ha) hb)
        (apply_mem_bilinSpan ha (J.mul_mem_left p hb)))
    (fun p x hx ↦ by
      refine bilinSpan_induction (motive := fun y ↦ B p y ∈ bilinSpan B I.toSubmodule J.toSubmodule)
        hx ?_ (by simp)
        (fun a b ha hb ↦ (map_add (B p) a b).symm ▸ Submodule.add_mem _ ha hb)
        (fun c a ha ↦ (map_smul (B p) c a).symm ▸ Submodule.smul_mem _ c ha)
      intro a ha b hb
      have hjac : B p (B a b) = B (B p a) b + B a (B p b) := by
        have h1 := hB.jacobi p a b
        have h2 : B a (B b p) = -B a (B p b) := by rw [hB.skew b p, map_neg]
        have h3 : B b (B p a) = -B (B p a) b := hB.skew b (B p a)
        rw [h2, h3] at h1
        exact eq_of_sub_eq_zero (by
          calc B p (B a b) - (B (B p a) b + B a (B p b))
              = B p (B a b) + -B a (B p b) + -B (B p a) b := by abel
            _ = 0 := h1)
      rw [hjac]
      exact Submodule.add_mem _ (apply_mem_bilinSpan (I.br_mem_left p ha) hb)
        (apply_mem_bilinSpan ha (J.br_mem_left p hb)))

/-- Underlying submodule of `brIdeal`. -/
@[simp]
theorem toSubmodule_brIdeal {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (I J : DialgebraIdeal (LinearMap.mul K P) B) :
    (brIdeal hB I J).toSubmodule = bilinSpan B I.toSubmodule J.toSubmodule := by
  rfl

/-- Helper: `I · J + [I, J]` is an ideal whenever `I` and `J` are ideals of a transposed Poisson
algebra. -/
def mulSupBrIdeal {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (I J : DialgebraIdeal (LinearMap.mul K P) B) : DialgebraIdeal (LinearMap.mul K P) B :=
  mkTPIdeal hB
    (bilinSpan (LinearMap.mul K P) I.toSubmodule J.toSubmodule ⊔
      bilinSpan B I.toSubmodule J.toSubmodule)
    (fun p x hx ↦ by
      set W := bilinSpan (LinearMap.mul K P) I.toSubmodule J.toSubmodule ⊔
        bilinSpan B I.toSubmodule J.toSubmodule
      rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rw [mul_add]
      refine W.add_mem ?_ (Submodule.mem_sup_right ((brIdeal hB I J).mul_mem_left p hx₂))
      refine bilinSpan_induction (motive := fun y ↦ p * y ∈ W) hx₁ ?_ (by simp)
        (fun a b ha hb ↦ mul_add p a b ▸ W.add_mem ha hb)
        (fun c a ha ↦ mul_smul_comm c p a ▸ W.smul_mem c ha)
      intro a ha b hb
      change p * (a * b) ∈ W
      rw [← mul_assoc]
      exact Submodule.mem_sup_left (apply_mem_bilinSpan (I.mul_mem_left p ha) hb))
    (fun p x hx ↦ by
      set W := bilinSpan (LinearMap.mul K P) I.toSubmodule J.toSubmodule ⊔
        bilinSpan B I.toSubmodule J.toSubmodule
      rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rw [map_add]
      refine W.add_mem ?_ (Submodule.mem_sup_right ((brIdeal hB I J).br_mem_left p hx₂))
      refine bilinSpan_induction (motive := fun y ↦ B p y ∈ W) hx₁ ?_ (by simp)
        (fun a b ha hb ↦ (map_add (B p) a b).symm ▸ W.add_mem ha hb)
        (fun c a ha ↦ (map_smul (B p) c a).symm ▸ W.smul_mem c ha)
      intro a ha b hb
      change B p (a * b) ∈ W
      rw [hB.skew]
      refine W.neg_mem (br_mul_left_mem_of_transposed hB ?_ ?_)
      · exact Submodule.mem_sup_left (apply_mem_bilinSpan ha (J.br_mem_right p hb))
      · rw [hB.skew]
        exact W.neg_mem (Submodule.mem_sup_right (apply_mem_bilinSpan (I.mul_mem_right p ha) hb)))

/-- Underlying submodule of `mulSupBrIdeal`. -/
@[simp]
theorem toSubmodule_mulSupBrIdeal {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (I J : DialgebraIdeal (LinearMap.mul K P) B) :
    (mulSupBrIdeal hB I J).toSubmodule =
      bilinSpan (LinearMap.mul K P) I.toSubmodule J.toSubmodule ⊔
        bilinSpan B I.toSubmodule J.toSubmodule := by
  rfl

/-- **Proposition `idealpro1` (lower central series)** (L431–433): if `I` is an ideal of a
transposed Poisson algebra, then `I^k` is an ideal of `P` for all `k ≥ 0`. -/
def lowerCentralSeriesIdeal {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (I : DialgebraIdeal (LinearMap.mul K P) B) : ℕ → DialgebraIdeal (LinearMap.mul K P) B
  | 0 => I
  | k + 1 => mulSupBrIdeal hB I (lowerCentralSeriesIdeal hB I k)

/-- Underlying submodule of `lowerCentralSeriesIdeal` equals `lowerCentralSeries`. -/
@[simp]
theorem toSubmodule_lowerCentralSeriesIdeal {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (I : DialgebraIdeal (LinearMap.mul K P) B) :
    ∀ k : ℕ, (lowerCentralSeriesIdeal hB I k).toSubmodule =
      lowerCentralSeries (LinearMap.mul K P) B I.toSubmodule k
  | 0 => by rw [lowerCentralSeriesIdeal, lowerCentralSeries_zero]
  | k + 1 => by
      rw [lowerCentralSeriesIdeal, toSubmodule_mulSupBrIdeal,
        toSubmodule_lowerCentralSeriesIdeal hB I k]
      have hsucc := lowerCentralSeries_succ_eq hB I.toSubalgebra k
      rw [DialgebraIdeal.toSubalgebra_toSubmodule] at hsucc
      exact hsucc.symm

/-- **Proposition `idealpro1` (derived series)** (L431–433): if `I` is an ideal of a transposed
Poisson algebra, then `I^(k)` is an ideal of `P` for all `k ≥ 0`. -/
def derivedSeriesIdeal {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (I : DialgebraIdeal (LinearMap.mul K P) B) : ℕ → DialgebraIdeal (LinearMap.mul K P) B
  | 0 => I
  | k + 1 => mulSupBrIdeal hB (derivedSeriesIdeal hB I k) (derivedSeriesIdeal hB I k)

/-- Underlying submodule of `derivedSeriesIdeal` equals `derivedSeries`. -/
@[simp]
theorem toSubmodule_derivedSeriesIdeal {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (I : DialgebraIdeal (LinearMap.mul K P) B) :
    ∀ k : ℕ, (derivedSeriesIdeal hB I k).toSubmodule =
      derivedSeries (LinearMap.mul K P) B I.toSubmodule k
  | 0 => by rw [derivedSeriesIdeal, derivedSeries_zero]
  | k + 1 => by
      rw [derivedSeriesIdeal, toSubmodule_mulSupBrIdeal, derivedSeries_succ,
        toSubmodule_derivedSeriesIdeal hB I k]

/-- **Remark `Ann_L`** (L497–499): if `I` is an ideal of a transposed Poisson algebra, then
`Ann_P(I)` is an ideal of `P`. -/
def annihilatorIdeal {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (I : DialgebraIdeal (LinearMap.mul K P) B) : DialgebraIdeal (LinearMap.mul K P) B :=
  mkTPIdeal hB (annihilator (LinearMap.mul K P) B I.toSubmodule)
    (fun p x hx ↦ by
      rw [mem_annihilator] at hx ⊢
      intro u hu
      have hxu := hx u hu
      have hpu := hx (p * u) (I.mul_mem_left p hu)
      simp only [LinearMap.mul_apply'] at hxu hpu ⊢
      have h1 : (p * x) * u = 0 := by rw [mul_assoc, mul_comm x u, hxu.2.1, mul_zero]
      have h2 : u * (p * x) = 0 := by rw [mul_comm, h1]
      have h3 : B (p * x) u = 0 := by
        have htl := hB.transposedLeibniz x u p
        have hzero : B x (p * u) = 0 := hpu.2.2.1
        have hzero2 : p * B x u = 0 := by rw [hxu.2.2.1, mul_zero]
        rw [hzero, add_zero, hzero2, smul_zero] at htl
        exact htl.symm
      have h4 : B u (p * x) = 0 := by rw [hB.skew, h3, neg_zero]
      exact ⟨h1, h2, h3, h4⟩)
    (fun p x hx ↦ by
      rw [mem_annihilator] at hx ⊢
      intro u hu
      have hxu := hx u hu
      have hbp := hx (B p u) (I.br_mem_left p hu)
      simp only [LinearMap.mul_apply'] at hxu hbp ⊢
      have h1 : B p x * u = 0 := by
        rw [mul_comm]
        have htl := hB.transposedLeibniz p x u
        have hu1 : B (u * p) x = 0 := (hx (u * p) (I.mul_mem_right p hu)).2.2.2
        have hu2 : B p (u * x) = 0 := by rw [hxu.2.1, map_zero]
        rw [hu1, hu2, add_zero] at htl
        exact (Submodule.mem_bot K).mp (inv_two_smul_mem ((Submodule.mem_bot K).mpr htl))
      have h2 : u * B p x = 0 := by rw [mul_comm, h1]
      have h3 : B (B p x) u = 0 := by
        have hjac := hB.jacobi p x u
        have hbxu : B p (B x u) = 0 := by rw [hxu.2.2.1, map_zero]
        have hbu : B x (B u p) = 0 := by
          rw [hB.skew u p, map_neg, hbp.2.2.1, neg_zero]
        rw [hbxu, hbu, zero_add, zero_add, hB.skew] at hjac
        exact neg_eq_zero.mp hjac
      have h4 : B u (B p x) = 0 := by rw [hB.skew, h3, neg_zero]
      exact ⟨h1, h2, h3, h4⟩)

/-- Underlying submodule of `annihilatorIdeal`. -/
@[simp]
theorem toSubmodule_annihilatorIdeal {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (I : DialgebraIdeal (LinearMap.mul K P) B) :
    (annihilatorIdeal hB I).toSubmodule = annihilator (LinearMap.mul K P) B I.toSubmodule := by
  rfl

omit [NeZero (2 : K)] in
/-- **Proposition `idealpro3` (Part 1, repaired)** (L501–503): if `I` is an ideal of a transposed
Poisson algebra `(P, ·, B)`, then `Ann_L(I)` is an ideal of `P`. -/
def annLIdeal {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (I : DialgebraIdeal (LinearMap.mul K P) B) : DialgebraIdeal (LinearMap.mul K P) B :=
  mkTPIdeal hB (annL B I.toSubmodule)
    (fun p x hx ↦ by
      rw [mem_annL] at hx ⊢
      intro u hu
      have htl := hB.transposedLeibniz x u p
      have h1 : B x u = 0 := hx u hu
      have h2 : B x (p * u) = 0 := hx (p * u) (I.mul_mem_left p hu)
      rw [h1, mul_zero, smul_zero, h2, add_zero] at htl
      exact htl.symm)
    (fun p x hx ↦ by
      rw [mem_annL] at hx ⊢
      intro u hu
      have hjac := hB.jacobi p x u
      have h1 : B p (B x u) = 0 := by rw [hx u hu, map_zero]
      have h2 : B x (B u p) = 0 := hx (B u p) (I.br_mem_right p hu)
      rw [h1, h2, zero_add, zero_add, hB.skew] at hjac
      exact neg_eq_zero.mp hjac)

omit [NeZero (2 : K)] in
/-- Underlying submodule of `annLIdeal`. -/
@[simp]
theorem toSubmodule_annLIdeal {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (I : DialgebraIdeal (LinearMap.mul K P) B) :
    (annLIdeal hB I).toSubmodule = annL B I.toSubmodule := by
  rfl

/-- Key transposed Poisson identity: `P_a^2([p, x]) = [P_a(p), P_a(x)]`. -/
theorem leftMulOp_sq_br {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (a p x : P) : (leftMulOp K a ^ 2) (B p x) = B (leftMulOp K a p) (leftMulOp K a x) := by
  have hmix := hB.mixed_mul_bracket p x a a
  have hlhs : B (p * a) (x * a) + B (p * a) (x * a) = (2 : ℕ) • B (a * p) (a * x) := by
    rw [mul_comm p a, mul_comm x a, two_nsmul]
  have hrhs : (2 : ℕ) • (a * a * B p x) = (2 : ℕ) • ((leftMulOp K a ^ 2) (B p x)) := by
    rw [pow_two, mul_apply_eq_comp, leftMulOp_apply, leftMulOp_apply, mul_assoc]
  rw [hlhs, hrhs] at hmix
  have hsub : (2 : ℕ) • ((leftMulOp K a ^ 2) (B p x) - B (a * p) (a * x)) = 0 := by
    rw [smul_sub, hmix, sub_self]
  have h0 : (leftMulOp K a ^ 2) (B p x) - B (a * p) (a * x) = 0 :=
    (Submodule.mem_bot K).mp (inv_two_smul_mem ((Submodule.mem_bot K).mpr hsub))
  rw [leftMulOp_apply, leftMulOp_apply]
  exact sub_eq_zero.mp h0

/-- Iterated identity: `P_a^(2k)([p, x]) = [P_a^k(p), P_a^k(x)]`. -/
theorem leftMulOp_two_mul_pow_br {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (a p x : P) :
    ∀ k : ℕ, (leftMulOp K a ^ (2 * k)) (B p x) =
      B ((leftMulOp K a ^ k) p) ((leftMulOp K a ^ k) x)
  | 0 => rfl
  | k + 1 => by
      have hexp : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [hexp, pow_add, mul_apply_eq_comp, leftMulOp_two_mul_pow_br hB a p x k,
        leftMulOp_sq_br hB a, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]

/-- **Proposition `idealpro3` (Part 2)** (L501–503): for every `a ∈ P`, the associative Engel
subspace `E_P^A(a)` is an ideal of the transposed Poisson algebra `(P, ·, B)`. -/
def engelAIdeal {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket) (a : P) :
    DialgebraIdeal (LinearMap.mul K P) B :=
  mkTPIdeal hB (engelA K a)
    (fun p x hx ↦ by
      rw [mem_engelA] at hx ⊢
      rcases hx with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hcomm : ∀ n : ℕ, (leftMulOp K a ^ n) (p * x) = p * (leftMulOp K a ^ n) x := by
        intro n
        induction n with
        | zero => rfl
        | succ m ihm =>
          rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihm, leftMulOp_apply,
            leftMulOp_apply, mul_left_comm]
      rw [hcomm k, hk, mul_zero])
    (fun p x hx ↦ by
      rw [mem_engelA] at hx ⊢
      rcases hx with ⟨k, hk⟩
      refine ⟨2 * k, ?_⟩
      rw [leftMulOp_two_mul_pow_br hB a p x k, hk, map_zero])

/-- Underlying submodule of `engelAIdeal`. -/
@[simp]
theorem toSubmodule_engelAIdeal {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (a : P) :
    (engelAIdeal hB a).toSubmodule = engelA K a := by
  rfl

end TransposedPoissonIdeals

/-! ### 3. Idempotents and Multiplicative Hom-Lie Structure (§2.2) -/

section Idempotents

variable {K P : Type*} [Field K] [NeZero (2 : K)] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

/-- **Proposition `idempotentlpro`** (L519–521): if `e` is an idempotent of `P_A`, then
`e * B x y = B (e * x) (e * y)` for all `x, y ∈ P`. -/
theorem idempotent_mul_br {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    {e : P} (he : IsIdempotentElem e) (x y : P) :
    e * B x y = B (e * x) (e * y) := by
  have hsq := leftMulOp_sq_br hB e x y
  rw [pow_two, mul_apply_eq_comp, leftMulOp_apply, leftMulOp_apply, leftMulOp_apply,
    leftMulOp_apply, ← mul_assoc, he.eq] at hsq
  exact hsq

omit [NeZero (2 : K)] in
/-- **Remark `Pehomomorphism`** (L535–537): for every `a ∈ P`, the left multiplication operator
`P_a` is a `1/2`-derivation of `(P, B)`. -/
theorem isHalfDerivation_leftMulOp {B : P →ₗ[K] P →ₗ[K] P} (hB : B.IsTransposedPoissonBracket)
    (a : P) : IsHalfDerivation B (leftMulOp K a) := by
  rw [isHalfDerivation_iff]
  intro x y
  simp only [leftMulOp_apply]
  exact hB.transposedLeibniz x y a

/-- For every `a ∈ P` in a transposed Poisson algebra `(P, ·, B)`, `(P, B, P_a)` is a Hom-Lie
algebra (`Jin_Hong_4_27__arxiv.tex:L544`). -/
theorem isHomLieAlgebra_leftMulOp {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) (a : P) :
    IsHomLieAlgebra B (leftMulOp K a) := by
  have : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  rw [isHomLieAlgebra_iff]
  refine ⟨hB.apply_self, fun x y z ↦ ?_⟩
  simp only [leftMulOp_apply]
  exact hB.homLie_jacobi a x y z

/-- **Corollary 2.18** (`Jin_Hong_4_27__arxiv.tex:L547-549`): for any idempotent `e` of `P_A`,
`(P, B, P_e)` is a multiplicative Hom-Lie algebra. -/
theorem isMultiplicativeHomLieAlgebra_idempotent {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) {e : P} (he : IsIdempotentElem e) :
    IsMultiplicativeHomLieAlgebra B (leftMulOp K e) := by
  have : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  rw [isMultiplicativeHomLieAlgebra_iff, isHomLieAlgebra_iff]
  refine ⟨⟨hB.apply_self, fun x y z ↦ ?_⟩, fun x y ↦ ?_⟩
  · simp only [leftMulOp_apply]
    exact hB.homLie_jacobi e x y z
  · simp only [leftMulOp_apply]
    exact idempotent_mul_br hB he x y

/-- **Corollary `idempotentcor` (part 1)** (L552–554): `P_e ∘ Q_e = Q_e`. -/
theorem leftMulOp_comp_leftBrOp_idempotent {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) {e : P} (he : IsIdempotentElem e) :
    leftMulOp K e ∘ₗ leftBrOp B e = leftBrOp B e := by
  ext x
  simp only [LinearMap.comp_apply, leftMulOp_apply, leftBrOp_apply]
  have htl := hB.transposedLeibniz e x e
  rw [he.eq] at htl
  have hid := idempotent_mul_br hB he e x
  rw [he.eq] at hid
  rw [← hid, two_nsmul] at htl
  exact add_right_cancel htl

/-- **Corollary `idempotentcor` (part 2)** (L552–554): `Q_e ∘ P_e = Q_e`. -/
theorem leftBrOp_comp_leftMulOp_idempotent {B : P →ₗ[K] P →ₗ[K] P}
    (hB : B.IsTransposedPoissonBracket) {e : P} (he : IsIdempotentElem e) :
    leftBrOp B e ∘ₗ leftMulOp K e = leftBrOp B e := by
  ext x
  simp only [LinearMap.comp_apply, leftMulOp_apply, leftBrOp_apply]
  have hid := idempotent_mul_br hB he e x
  rw [he.eq] at hid
  rw [← hid]
  have h1 := LinearMap.congr_fun (leftMulOp_comp_leftBrOp_idempotent hB he) x
  simpa only [LinearMap.comp_apply, leftMulOp_apply, leftBrOp_apply] using h1

end Idempotents

end Papers.arxiv_2604_25586
