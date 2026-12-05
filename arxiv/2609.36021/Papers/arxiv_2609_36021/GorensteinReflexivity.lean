module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh S. Kadu, Vishnu Tanpure, "Zero
   divisors of Gorenstein Rings", arXiv:2609.36021, https://arxiv.org/abs/2609.36021v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2609_36021.ArtinianProduct

import TauCeti.Algebra.Module.Injective.SelfInjective

/-!
# Reflexivity of Finitely Generated Modules and the Local Gorenstein Equivalence

This module completes the four-way characterization of Gorenstein Artinian local rings from
Bruns–Herzog `[BH, Proposition 3.2.15]` under standard Lean axioms, proving that a commutative
Artinian local ring $(R, \mathfrak{m}, k)$ is Gorenstein if and only if every finitely generated
$R$-module is reflexive (`Module.IsReflexive R M`):

1. **Quotient duals and exactness of $\mathrm{Hom}_R(-, R)$**: canonical linear equivalence
   $\mathrm{Hom}_R(R / I, R) \simeq_R (0 :_R I)$ (`dualQuotientEquivSocle`), injectivity of the
   bidual evaluation map `Module.Dual.eval R M` over any Gorenstein Artinian local ring, and length
   additivity of `Module.Dual R` along submodules.
2. **Length preservation and reflexivity**: equality
   $\mathrm{length}_R(\mathrm{Hom}_R(M, R)) = \mathrm{length}_R(M)$ for every finite-length
   $R$-module $M$ over a Gorenstein Artinian local ring, implying `Module.IsReflexive R M` for all
   finitely generated $R$-modules $M$; conversely, reflexivity of cyclic modules $R / I$ forces
   double-annihilator recovery $\mathrm{ann}(\mathrm{ann}(I)) = I$.
3. **Four-way local Gorenstein equivalence (`isGorensteinArtin_prelim_tfae`)**: equivalence of
   `IsLocalRing.IsGorensteinArtin R`, reflexivity of all finitely generated $R$-modules,
   `∀ I : Ideal R, I.annihilator.annihilator = I`, and `∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥`.

## Main declarations

* `Papers.arxiv_2609_36021.dualQuotientEquivSocle`,
  `Papers.arxiv_2609_36021.eval_injective_of_isGorensteinArtin`,
  `Papers.arxiv_2609_36021.length_dual_eq_of_isGorensteinArtin`,
  `Papers.arxiv_2609_36021.isReflexive_of_isGorensteinArtin`.
* `Papers.arxiv_2609_36021.isGorensteinArtin_iff_forall_isReflexive`,
  `Papers.arxiv_2609_36021.isGorensteinArtin_prelim_tfae`.

## Source correspondence

* Section 2, Preliminaries 2.8 (`[BH, 3.2.15]`, items (i)–(iv)):
  `dualQuotientEquivSocle`, `length_dual_eq_of_isGorensteinArtin`,
  `isReflexive_of_isGorensteinArtin`, `isGorensteinArtin_iff_forall_isReflexive`,
  `isGorensteinArtin_prelim_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_36021

universe u

section QuotientDualAndLength

/-- For any ideal `I` of a commutative ring `R`, the dual module `Module.Dual R (R ⧸ I)` is
canonically `R`-linearly isomorphic to the ideal socle `I.socle R = (0 :_R I)`. -/
def dualQuotientEquivSocle {R : Type*} [CommRing R] (I : Ideal R) :
    Module.Dual R (R ⧸ I) ≃ₗ[R] I.socle R where
  toFun f := ⟨f (Ideal.Quotient.mk I 1), fun a ha ↦ by
    have hmk : a • Ideal.Quotient.mk I 1 = (0 : R ⧸ I) := by
      change Ideal.Quotient.mk I (a * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    calc a • f (Ideal.Quotient.mk I 1)
        = f (a • Ideal.Quotient.mk I 1) := (f.map_smul a _).symm
      _ = 0 := by rw [hmk, map_zero]⟩
  invFun s := Submodule.liftQ I (LinearMap.toSpanSingleton R R s.1) fun a ha ↦ by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact s.2 a ha
  left_inv f := LinearMap.ext fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    change r • f (Ideal.Quotient.mk I 1) = f (Ideal.Quotient.mk I r)
    rw [← f.map_smul]
    congr 1
    change Ideal.Quotient.mk I (r * 1) = Ideal.Quotient.mk I r
    rw [mul_one]
  right_inv s := Subtype.ext <| by
    change (1 : R) • s.1 = s.1
    exact one_smul R s.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional forward evaluation of `dualQuotientEquivSocle` on `(1 : R ⧸ I)`. -/
theorem dualQuotientEquivSocle_def {R : Type*} [CommRing R] (I : Ideal R)
    (f : Module.Dual R (R ⧸ I)) :
    (dualQuotientEquivSocle I f : R) = f (Ideal.Quotient.mk I 1) := rfl

/-- Evaluation of `dualQuotientEquivSocle` on `f : Module.Dual R (R ⧸ I)`. -/
@[simp, grind =]
theorem coe_dualQuotientEquivSocle_apply {R : Type*} [CommRing R] (I : Ideal R)
    (f : Module.Dual R (R ⧸ I)) :
    (dualQuotientEquivSocle I f : R) = f (Ideal.Quotient.mk I 1) := rfl

/-- Inverse evaluation of `dualQuotientEquivSocle` on a residue class `Ideal.Quotient.mk I r`. -/
@[simp, grind =]
theorem dualQuotientEquivSocle_symm_apply {R : Type*} [CommRing R] (I : Ideal R)
    (s : I.socle R) (r : R) :
    (dualQuotientEquivSocle I).symm s (Ideal.Quotient.mk I r) = r • s.1 := rfl

/-- Over a Gorenstein Artinian local ring `R`, the canonical evaluation map
`Module.Dual.eval R M : M →ₗ[R] Module.Dual R (Module.Dual R M)` is injective for every `R`-module
`M` in the same universe. -/
theorem eval_injective_of_isGorensteinArtin {R : Type u} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] [hG : IsLocalRing.IsGorensteinArtin R]
    (M : Type u) [AddCommGroup M] [Module R M] :
    Function.Injective (Module.Dual.eval R M) := by
  have _ : Module.Injective R R := hG.injective
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  let f : R →ₗ[R] M := LinearMap.toSpanSingleton R M x
  let J : Ideal R := LinearMap.ker f
  have hker_ne_top : J ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R) ∈ J := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h1
    exact hx0 h1
  have hsoc_ne_bot : J.socle R ≠ ⊥ := fun hbot ↦ by
    have hrec := hG.socle_socle_eq_self J
    rw [hbot, Ideal.socle_bot] at hrec
    exact hker_ne_top hrec.symm
  obtain ⟨s, hs_soc, hs_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsoc_ne_bot
  let g : R →ₗ[R] R := LinearMap.toSpanSingleton R R s
  have hker_le : LinearMap.ker f ≤ LinearMap.ker g := fun r hr ↦ by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact Ideal.mem_socle_iff.mp hs_soc r hr
  obtain ⟨h, hh⟩ := (LinearMap.exists_comp_eq_iff_ker_le f g).mpr hker_le
  have hhx : h x = s := by
    have h1 := LinearMap.congr_fun hh 1
    simpa [f, g, LinearMap.toSpanSingleton_apply] using h1
  have eval0 : h x = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) h
  exact hs_ne (hhx.symm.trans eval0)

private lemma length_dual_add_of_submodule {R : Type u} [CommRing R] [Module.Injective R R]
    {M : Type u} [AddCommGroup M] [Module R M] (A : Submodule R M) :
    Module.length R (Module.Dual R M) =
      Module.length R (Module.Dual R (M ⧸ A)) + Module.length R (Module.Dual R A) := by
  have hinj : Function.Injective A.mkQ.dualMap := fun φ ψ h ↦
    LinearMap.ext fun q ↦ by
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective A q
      exact LinearMap.congr_fun h m
  have hsurj : Function.Surjective A.subtype.dualMap := fun g ↦
    (LinearMap.exists_comp_eq_iff_ker_le A.subtype g).mpr
      (by rw [LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective A)]; exact bot_le)
  have hexact : Function.Exact A.mkQ.dualMap A.subtype.dualMap := fun h ↦ by
    rw [Set.mem_range]
    refine ⟨fun h0 ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
    · have hA : A ≤ LinearMap.ker h := fun a ha ↦ by
        simpa using LinearMap.congr_fun h0 ⟨a, ha⟩
      exact ⟨Submodule.liftQ A h hA, Submodule.liftQ_mkQ A h hA⟩
    · apply LinearMap.ext
      intro a
      rw [← hφ]
      change φ (Submodule.mkQ A a.1) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr a.2, map_zero]
  exact Module.length_eq_add_of_exact A.mkQ.dualMap A.subtype.dualMap hinj hsurj hexact

private lemma length_dual_eq_aux {R : Type u} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] [hG : IsLocalRing.IsGorensteinArtin R] :
    ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [IsArtinian R M],
      Module.length R M = n → Module.length R (Module.Dual R M) = n
  | 0, M, _, _, _, hlen => by
    have h0 : Module.length R M = 0 := by simpa using hlen
    have _ : Subsingleton M := Module.length_eq_zero_iff.mp h0
    have _ : Subsingleton (Module.Dual R M) :=
      ⟨fun f g ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    simp
  | n + 1, M, _, _, _, hlen => by
    have _ : Module.Injective R R := hG.injective
    have hNt : Nontrivial M := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have h0 : Module.length R M = 0 := Module.length_eq_zero_iff.mpr hsub
      rw [h0] at hlen
      exact Nat.succ_ne_zero n (Nat.cast_eq_zero.mp hlen.symm)
    have htop_ne : (⊤ : Submodule R M) ≠ ⊥ := by
      intro hbot
      obtain ⟨x, y, hxy⟩ := hNt
      have hx : x ∈ (⊥ : Submodule R M) := hbot ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule R M) := hbot ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at hx hy
      exact hxy (hx.trans hy.symm)
    obtain ⟨A, hA_atom⟩ := (IsAtomic.eq_bot_or_exists_atom_le (⊤ : Submodule R M)).resolve_left
      htop_ne
    have _ : IsSimpleModule R A := isSimpleModule_iff_isAtom.mpr hA_atom.1
    obtain ⟨eA⟩ := IsLocalRing.nonempty_linearEquiv_quotient_maximalIdeal_of_isSimpleModule R A
    have hlenA : Module.length R A = 1 := Module.length_eq_one R A
    have hsum := Submodule.length_add_length_quotient A
    rw [hlenA, hlen, add_comm] at hsum
    have hlenQ : Module.length R (M ⧸ A) = n := by
      have hsum' : Module.length R (M ⧸ A) + 1 = (n : ℕ∞) + 1 := by simpa [Nat.cast_add] using hsum
      exact WithTop.add_right_cancel (by decide : (1 : ℕ∞) ≠ ⊤) hsum'
    have hDualA : Module.length R (Module.Dual R A) = 1 := by
      rw [eA.dualMap.symm.length_eq,
        (dualQuotientEquivSocle (IsLocalRing.maximalIdeal R)).length_eq]
      exact hG.length_socle_eq_one
    rw [length_dual_add_of_submodule A, length_dual_eq_aux n (M ⧸ A) hlenQ, hDualA]
    simp [Nat.cast_add]

private lemma finite_dual_of_finite {R : Type*} [CommRing R] [IsNoetherianRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.Finite R (Module.Dual R M) := by
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' R M
  have hp_inj : Function.Injective p.dualMap := fun φ ψ h ↦
    LinearMap.ext fun m ↦ by
      obtain ⟨v, rfl⟩ := hp m
      exact LinearMap.congr_fun h v
  let piEval : Module.Dual R (Fin k → R) →ₗ[R] (Fin k → R) :=
    { toFun := fun φ i ↦ φ (Pi.single i 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpi_inj : Function.Injective piEval := fun φ ψ h ↦ by
    apply LinearMap.pi_ext'
    intro i
    apply LinearMap.ext
    intro r
    have hi : φ (Pi.single i 1) = ψ (Pi.single i 1) := congrFun h i
    have hsingle : Pi.single i r = r • Pi.single i (1 : R) :=
      funext fun j ↦ by by_cases hij : j = i <;> simp [hij]
    change φ (Pi.single i r) = ψ (Pi.single i r)
    rw [hsingle, φ.map_smul, ψ.map_smul, hi]
  let compMap : Module.Dual R M →ₗ[R] (Fin k → R) := piEval.comp p.dualMap
  have _ : IsNoetherian R (Module.Dual R M) :=
    isNoetherian_of_linearEquiv (LinearEquiv.ofInjective compMap (hpi_inj.comp hp_inj)).symm
  exact inferInstance

/-- Over a Gorenstein Artinian local ring `R`, the `R`-module length of `Module.Dual R M` equals
the `R`-module length of `M` for every finitely generated `R`-module `M`. -/
theorem length_dual_eq_of_isGorensteinArtin {R : Type u} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] [IsLocalRing.IsGorensteinArtin R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.length R (Module.Dual R M) = Module.length R M := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (Module.length_ne_top (R := R) (M := M))
  rw [← hn]
  exact length_dual_eq_aux n M hn.symm

/-- Every finitely generated module `M` over a Gorenstein Artinian local ring `R` is reflexive
(`Module.IsReflexive R M`). -/
theorem isReflexive_of_isGorensteinArtin {R : Type u} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] [IsLocalRing.IsGorensteinArtin R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.IsReflexive R M := by
  have _ : Module.Finite R (Module.Dual R M) := finite_dual_of_finite M
  have _ : Module.Finite R (Module.Dual R (Module.Dual R M)) :=
    finite_dual_of_finite (Module.Dual R M)
  have hlen : Module.length R M = Module.length R (Module.Dual R (Module.Dual R M)) := by
    rw [length_dual_eq_of_isGorensteinArtin (Module.Dual R M),
      length_dual_eq_of_isGorensteinArtin M]
  exact ⟨LinearMap.bijective_of_injective_of_length_eq (eval_injective_of_isGorensteinArtin M) hlen⟩

/-- Over a commutative Artinian local ring `R`, `IsLocalRing.IsGorensteinArtin R` holds if and only
if every finitely generated `R`-module in the same universe is reflexive. -/
theorem isGorensteinArtin_iff_forall_isReflexive (R : Type u) [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] :
    IsLocalRing.IsGorensteinArtin R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
        Module.IsReflexive R M := by
  refine ⟨fun hG M _ _ _ ↦ @isReflexive_of_isGorensteinArtin R _ _ _ hG M _ _ _, fun hRefl ↦ ?_⟩
  rw [isGorensteinArtin_iff_forall_annihilator_annihilator]
  intro I
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.le_annihilator_annihilator I)
  have _ : Module.IsReflexive R (R ⧸ I) := hRefl (R ⧸ I)
  have hinj : Function.Injective (Module.Dual.eval R (R ⧸ I)) :=
    (Module.bijective_dual_eval R (R ⧸ I)).1
  have heval0 : Module.Dual.eval R (R ⧸ I) (Ideal.Quotient.mk I x) = 0 := by
    ext f
    change f (Ideal.Quotient.mk I x) = 0
    have hq : Ideal.Quotient.mk I x = x • Ideal.Quotient.mk I 1 := by
      change Ideal.Quotient.mk I x = Ideal.Quotient.mk I (x * 1)
      rw [mul_one]
    have hf1 : f (Ideal.Quotient.mk I 1) ∈ I.annihilator := by
      rw [← Ideal.socle_self_eq_annihilator]
      exact (dualQuotientEquivSocle I f).2
    rw [hq, f.map_smul, smul_eq_mul]
    exact Submodule.mem_annihilator.mp hx _ hf1
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact hinj (heval0.trans (map_zero _).symm)

/-- Four-way equivalence (`List.TFAE`) for a commutative Artinian local ring `(R, 𝔪_R)` between:
1. `IsLocalRing.IsGorensteinArtin R` ($\dim_k \mathrm{Soc}(R) = 1$);
2. every finitely generated `R`-module is reflexive (`Module.IsReflexive R M`);
3. `I.annihilator.annihilator = I` for every ideal `I : Ideal R`;
4. `I ⊓ J ≠ ⊥` for all nonzero ideals `I, J : Ideal R`. -/
theorem isGorensteinArtin_prelim_tfae (R : Type u) [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] :
    List.TFAE
      [ IsLocalRing.IsGorensteinArtin R,
        ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
          Module.IsReflexive R M,
        ∀ I : Ideal R, I.annihilator.annihilator = I,
        ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥ ] := by
  tfae_have 1 ↔ 2 := isGorensteinArtin_iff_forall_isReflexive R
  tfae_have 1 ↔ 3 := isGorensteinArtin_iff_forall_annihilator_annihilator
  tfae_have 1 ↔ 4 := isGorensteinArtin_iff_forall_inf_ne_bot
  tfae_finish

end QuotientDualAndLength

end Papers.arxiv_2609_36021
