module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Cames van Batenburg and Samuel Korsky,
   "Asymptotically attaining the Moore bound", arXiv:2608.03965 (v1),
   https://arxiv.org/abs/2608.03965. Original paper copyright (c) 2026 Wouter Cames van Batenburg
   and Samuel Korsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2608_03965.FlagRouting
public import Papers.arxiv_2608_03965.PrimeAsymptotics

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Enumeration of Complete Flags, Compatible Extensions, and Halved Subflags

This module formalizes the finite-field realization and flag-enumeration results from Wouter Cames
van Batenburg and Samuel Korsky, *Asymptotically attaining the Moore bound* (`arXiv:2608.03965v1`),
under standard Lean axioms:

1. **Canonical finite fields of prime-power order**: for every prime power $q = p^e$,
   `GaloisField.PrimePowField q hq` realizes $\mathbb{F}_q$ via `GaloisField` with exact
   cardinality $q$.
2. **Finiteness and $[t]_q!$ enumeration of complete flags**: over any finite division ring $F$ of
   cardinality $q = |F|$, `Module.CompleteFlag F t V`, `Module.OddSubflag F t V`, and
   `Module.EvenSubflag F t V` are finite, and when $\dim_F V = t$, the number of complete flags in
   $V$ is the $q$-factorial $[t]_q!$ (`Module.CompleteFlag.natCard_eq_qFactorial`).
3. **Counting compatible extensions and halved subflags in odd dimension $2k + 1$**: in a
   $(2k + 1)$-dimensional left vector space $V$ over a finite division ring $F$ of cardinality $q$,
   every even-rank partial subflag $P \in \mathcal{P}_{\mathrm{even}}(V)$ admits $(q + 1)^k$
   compatible odd-rank partial subflags $Q \in \mathcal{P}_{\mathrm{odd}}(V)$, and symmetrically
   every odd-rank partial subflag admits $(q + 1)^k$ compatible even-rank partial subflags. Double
   counting complete flags by their even-rank or odd-rank subflags yields
   $|\mathcal{P}_{\mathrm{even}}(V)| = |\mathcal{P}_{\mathrm{odd}}(V)| = [2k + 1]_q! / (q + 1)^k$.

## Main declarations

- `GaloisField.PrimePowField`, `GaloisField.primePowField_def`,
  `GaloisField.instFieldPrimePowField`, `GaloisField.instFinitePrimePowField`,
  `GaloisField.instInhabitedPrimePowField`, `GaloisField.instCharPPrimePowField`,
  `GaloisField.natCard_primePowField`, `GaloisField.instFintypePrimePowField`,
  `GaloisField.card_primePowField`: canonical finite field $\mathbb{F}_q$ of prime-power order $q$.
- `Module.PartialFlag.instFinite`, `Module.CompleteFlag.instFinite`,
  `Module.OddSubflag.instFinite`, `Module.EvenSubflag.instFinite`: finiteness of partial flags,
  complete flags, and odd/even partial subflags.
- `Module.CompleteFlag.natCard_eq_qFactorial`, `Module.CompleteFlag.natCard_fin_fun`,
  `Module.CompleteFlag.natCard_primePowField_fin_fun`: enumeration $|\mathrm{Fl}_t(V)| = [t]_q!$
  over a finite division ring of cardinality $q$ and over $\mathbb{F}_q^t$.
- `Module.CompleteFlag.equivSigmaEvenSubflagCompatible`,
  `Module.CompleteFlag.equivSigmaOddSubflagCompatible`: canonical equivalences fibered over
  `Module.EvenSubflag` and `Module.OddSubflag` via `Module.SubflagCompatible`.
- `Module.EvenSubflag.natCard_compatible_oddSubflag`,
  `Module.OddSubflag.natCard_compatible_evenSubflag`: exact count $(q + 1)^k$ of compatible
  subflag extensions in dimension $2k + 1$.
- `Module.EvenSubflag.natCard_mul_pow`, `Module.OddSubflag.natCard_mul_pow`,
  `Module.EvenSubflag.natCard_eq_halvedFlagOrderFormula`,
  `Module.OddSubflag.natCard_eq_halvedFlagOrderFormula`,
  `Module.EvenSubflag.natCard_fin_fun`, `Module.OddSubflag.natCard_fin_fun`,
  `Module.EvenSubflag.natCard_primePowField_fin_fun`,
  `Module.OddSubflag.natCard_primePowField_fin_fun`: double-counting identities and order formulas
  $|\mathcal{P}_{\mathrm{even}}(V)| = |\mathcal{P}_{\mathrm{odd}}(V)| = [2k + 1]_q! / (q + 1)^k$.

## Source correspondence

`degree_diameter_CamesvanBatenburg_Korsky_version4august2026.tex`
(`arXiv:2608.03965v1`):
- Section 2, complete-flag count $[t]_q!$ (`lines 241–245`):
  `GaloisField.PrimePowField`, `GaloisField.natCard_primePowField`,
  `GaloisField.card_primePowField`, `Module.CompleteFlag.instFinite`,
  `Module.CompleteFlag.natCard_eq_qFactorial`, `Module.CompleteFlag.natCard_fin_fun`,
  `Module.CompleteFlag.natCard_primePowField_fin_fun`.
- Section 3, Proposition 3.1 (`\label{prop:H}`, `\eqref{eq:H-order}`, `lines 256, 276–282`):
  `Module.OddSubflag.instFinite`, `Module.EvenSubflag.instFinite`,
  `Module.CompleteFlag.equivSigmaEvenSubflagCompatible`,
  `Module.CompleteFlag.equivSigmaOddSubflagCompatible`,
  `Module.EvenSubflag.natCard_compatible_oddSubflag`,
  `Module.OddSubflag.natCard_compatible_evenSubflag`,
  `Module.EvenSubflag.natCard_mul_pow`, `Module.OddSubflag.natCard_mul_pow`,
  `Module.EvenSubflag.natCard_eq_halvedFlagOrderFormula`,
  `Module.OddSubflag.natCard_eq_halvedFlagOrderFormula`,
  `Module.EvenSubflag.natCard_fin_fun`, `Module.OddSubflag.natCard_fin_fun`,
  `Module.EvenSubflag.natCard_primePowField_fin_fun`,
  `Module.OddSubflag.natCard_primePowField_fin_fun`.
-/

@[expose] public section

namespace Papers.arxiv_2608_03965

/-! ### Canonical finite field of prime-power order -/

namespace GaloisField

open _root_.GaloisField

/-- Canonical finite field $\mathbb{F}_q$ of order $q$ for a prime power $q$, realized as
`GaloisField q.minFac (q.factorization q.minFac)`. -/
def PrimePowField (q : ℕ) (hq : IsPrimePow q) : Type :=
  @GaloisField q.minFac ⟨Nat.minFac_prime hq.ne_one⟩ (q.factorization q.minFac)

/-- Definitional unfolding of `GaloisField.PrimePowField`. -/
theorem primePowField_def (q : ℕ) (hq : IsPrimePow q) :
    PrimePowField q hq =
      @GaloisField q.minFac ⟨Nat.minFac_prime hq.ne_one⟩ (q.factorization q.minFac) :=
  rfl

/-- Field structure on `GaloisField.PrimePowField q hq`. -/
noncomputable instance instFieldPrimePowField (q : ℕ) (hq : IsPrimePow q) :
    Field (PrimePowField q hq) :=
  have : Fact q.minFac.Prime := ⟨Nat.minFac_prime hq.ne_one⟩
  inferInstanceAs (Field (GaloisField q.minFac (q.factorization q.minFac)))

/-- Finiteness of `GaloisField.PrimePowField q hq`. -/
instance instFinitePrimePowField (q : ℕ) (hq : IsPrimePow q) :
    Finite (PrimePowField q hq) :=
  have : Fact q.minFac.Prime := ⟨Nat.minFac_prime hq.ne_one⟩
  inferInstanceAs (Finite (GaloisField q.minFac (q.factorization q.minFac)))

/-- `Inhabited` instance on `GaloisField.PrimePowField q hq` with default element `0`. -/
noncomputable instance instInhabitedPrimePowField (q : ℕ) (hq : IsPrimePow q) :
    Inhabited (PrimePowField q hq) :=
  ⟨0⟩

/-- Characteristic `q.minFac` instance on `GaloisField.PrimePowField q hq`. -/
instance instCharPPrimePowField (q : ℕ) (hq : IsPrimePow q) :
    CharP (PrimePowField q hq) q.minFac :=
  have : Fact q.minFac.Prime := ⟨Nat.minFac_prime hq.ne_one⟩
  inferInstanceAs (CharP (GaloisField q.minFac (q.factorization q.minFac)) q.minFac)

/-- The `Nat.card` of `GaloisField.PrimePowField q hq` equals $q$. -/
@[grind =]
theorem natCard_primePowField (q : ℕ) (hq : IsPrimePow q) :
    Nat.card (PrimePowField q hq) = q := by
  have : Fact q.minFac.Prime := ⟨Nat.minFac_prime hq.ne_one⟩
  have hne : q.factorization q.minFac ≠ 0 := Nat.factorization_minFac_ne_zero hq.one_lt
  exact (GaloisField.card q.minFac (q.factorization q.minFac) hne).trans
    hq.minFac_pow_factorization_eq

/-- Noncomputable `Fintype` instance on `GaloisField.PrimePowField q hq`. -/
noncomputable instance instFintypePrimePowField (q : ℕ) (hq : IsPrimePow q) :
    Fintype (PrimePowField q hq) :=
  Fintype.ofFinite (PrimePowField q hq)

/-- The `Fintype.card` of `GaloisField.PrimePowField q hq` equals $q$. -/
@[simp]
theorem card_primePowField (q : ℕ) (hq : IsPrimePow q) :
    Fintype.card (PrimePowField q hq) = q := by
  rw [← Nat.card_eq_fintype_card, natCard_primePowField]

end GaloisField

/-! ### Finiteness and $[t]_q!$ enumeration of complete flags -/

namespace Module

open _root_.Module

private lemma natCard_sigma_const {α : Type*} [Finite α] {β : α → Type*} [∀ a, Finite (β a)]
    (c : ℕ) (h : ∀ a, Nat.card (β a) = c) :
    Nat.card (Sigma β) = Nat.card α * c := by
  cases nonempty_fintype α
  rw [Nat.card_sigma, Finset.sum_congr rfl fun a _ ↦ h a, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card]

section FlagFiniteness

/-- Over any division ring $F$, partial flags of profile $d$ in a finite module $V$ form a finite
type. -/
instance PartialFlag.instFinite {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {r : ℕ} (d : Fin r → ℕ) [Finite V] : Finite (PartialFlag F d V) :=
  _root_.Finite.of_injective PartialFlag.subspace fun _ _ h ↦
    PartialFlag.ext (funext fun j ↦ congrFun h j)

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]

/-- Over a finite division ring $F$, complete flags of length $t$ in any left $F$-vector space $V$
form a finite type. -/
instance CompleteFlag.instFinite (t : ℕ) : Finite (CompleteFlag F t V) := by
  rcases isEmpty_or_nonempty (CompleteFlag F t V) with _ | ⟨⟨F₀⟩⟩
  · infer_instance
  · have : FiniteDimensional F V := F₀.finiteDimensional_ambient
    have : Finite V := Module.finite_of_finite F
    exact _root_.Finite.of_injective CompleteFlag.subspace fun _ _ h ↦
      CompleteFlag.ext (funext fun i ↦ congrFun h i)

/-- Over a finite division ring $F$, odd-rank partial subflags $\mathcal{P}_{\mathrm{odd}}(V)$ of
complete flags of length $t$ form a finite type. -/
instance OddSubflag.instFinite (t : ℕ) : Finite (OddSubflag F t V) :=
  _root_.Finite.of_surjective
    (fun G : CompleteFlag F t V ↦
      (⟨CompleteFlag.oddSubflag G, mem_oddSubflagSet_iff.mpr ⟨G, rfl⟩⟩ : OddSubflag F t V))
    fun ⟨_, hQ⟩ ↦
      let ⟨G, hG⟩ := mem_oddSubflagSet_iff.mp hQ
      ⟨G, Subtype.ext hG⟩

/-- Over a finite division ring $F$, even-rank partial subflags $\mathcal{P}_{\mathrm{even}}(V)$ of
complete flags of length $t$ form a finite type. -/
instance EvenSubflag.instFinite (t : ℕ) : Finite (EvenSubflag F t V) :=
  _root_.Finite.of_surjective
    (fun G : CompleteFlag F t V ↦
      (⟨CompleteFlag.evenSubflag G, mem_evenSubflagSet_iff.mpr ⟨G, rfl⟩⟩ : EvenSubflag F t V))
    fun ⟨_, hP⟩ ↦
      let ⟨G, hG⟩ := mem_evenSubflagSet_iff.mp hP
      ⟨G, Subtype.ext hG⟩

end FlagFiniteness

section CompleteFlagStepEquiv

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

private theorem finrank_map_mkQ_of_le [FiniteDimensional F V] {U L : Submodule F V} (hLU : L ≤ U) :
    Module.finrank F ↥(U.map L.mkQ) + Module.finrank F L = Module.finrank F U := by
  let f : U →ₗ[F] V ⧸ L := L.mkQ.domRestrict U
  have hNull := LinearMap.finrank_range_add_finrank_ker f
  have hRange : LinearMap.range f = U.map L.mkQ := by ext q; simp [f]
  have hKerMap : (LinearMap.ker f).map U.subtype = L := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, f,
      LinearMap.domRestrict_apply, ← LinearMap.mem_ker (f := L.mkQ), Submodule.ker_mkQ]
    exact ⟨fun ⟨_, hxL, hxv⟩ ↦ hxv ▸ hxL, fun hvL ↦ ⟨⟨v, hLU hvL⟩, hvL, rfl⟩⟩
  have hKerDim : Module.finrank F ↥(LinearMap.ker f) = Module.finrank F L := by
    have heq := ((LinearMap.ker f).equivMapOfInjective U.subtype U.injective_subtype).finrank_eq
    rwa [hKerMap] at heq
  rwa [hRange, hKerDim] at hNull

private theorem finrank_comap_mkQ_eq [FiniteDimensional F V] (L : Submodule F V)
    (U : Submodule F (V ⧸ L)) :
    Module.finrank F ↥(U.comap L.mkQ) = Module.finrank F U + Module.finrank F L := by
  let f : ↥(U.comap L.mkQ) →ₗ[F] V ⧸ L := L.mkQ.domRestrict (U.comap L.mkQ)
  have hNull := LinearMap.finrank_range_add_finrank_ker f
  have hRange : LinearMap.range f = U := by
    refine le_antisymm ?_ fun q hq ↦ ?_
    · rintro _ ⟨x, rfl⟩; exact x.2
    · obtain ⟨v, rfl⟩ := L.mkQ_surjective q; exact ⟨⟨v, hq⟩, rfl⟩
  have hL : L ≤ U.comap L.mkQ := fun w hw ↦ by
    have hw0 : L.mkQ w = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
    rw [Submodule.mem_comap, hw0]
    exact U.zero_mem
  have hKerMap : (LinearMap.ker f).map (U.comap L.mkQ).subtype = L := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, f,
      LinearMap.domRestrict_apply, ← LinearMap.mem_ker (f := L.mkQ), Submodule.ker_mkQ]
    exact ⟨fun ⟨_, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ⟨⟨v, hL hv⟩, hv, rfl⟩⟩
  have hKerDim : Module.finrank F ↥(LinearMap.ker f) = Module.finrank F L := by
    have heq := ((LinearMap.ker f).equivMapOfInjective _ (Submodule.injective_subtype _)).finrank_eq
    rwa [hKerMap] at heq
  rw [hRange, hKerDim] at hNull
  exact hNull.symm

private def projQuotCompleteFlag {t : ℕ} (G : CompleteFlag F (t + 1) V) :
    CompleteFlag F t (V ⧸ G.subspace (Fin.succ 0)) where
  subspace m := (G.subspace m.succ).map (G.subspace (Fin.succ 0)).mkQ
  subspace_zero := by
    refine le_antisymm ?_ bot_le
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.mem_bot F).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hx)
  subspace_last := by
    have hlast : (Fin.last t).succ = Fin.last (t + 1) := rfl
    rw [hlast, G.subspace_last, Submodule.map_top,
      LinearMap.range_eq_top.mpr (G.subspace (Fin.succ 0)).mkQ_surjective]
  mono _ _ h := Submodule.map_mono (G.mono (Fin.succ_le_succ_iff.mpr h))
  finrank_subspace m := by
    have := G.finiteDimensional_ambient
    let L := G.subspace (Fin.succ 0)
    have hL_le : L ≤ G.subspace m.succ := G.mono (Fin.succ_le_succ_iff.mpr (Fin.zero_le m))
    have hsum := finrank_map_mkQ_of_le hL_le
    have hL1 : Module.finrank F L = 1 := G.finrank_subspace (Fin.succ 0)
    have hm1 : Module.finrank F (G.subspace m.succ) = m.val + 1 := G.finrank_subspace m.succ
    rw [hL1, hm1] at hsum
    change Module.finrank F ↥((G.subspace m.succ).map L.mkQ) = m.val
    omega

private def liftCompleteFlagSubspace {t : ℕ} (L : Submodule F V) (H : CompleteFlag F t (V ⧸ L))
    (i : Fin (t + 2)) : Submodule F V :=
  if i.val = 0 then ⊥
  else if i.val = 1 then L
  else (H.subspace ⟨i.val - 1, by omega⟩).comap L.mkQ

private lemma liftCompleteFlagSubspace_eq_bot {t : ℕ} (L : Submodule F V)
    (H : CompleteFlag F t (V ⧸ L)) {i : Fin (t + 2)} (h0 : i.val = 0) :
    liftCompleteFlagSubspace L H i = ⊥ := by
  simp [liftCompleteFlagSubspace, h0]

private lemma liftCompleteFlagSubspace_eq_line {t : ℕ} (L : Submodule F V)
    (H : CompleteFlag F t (V ⧸ L)) {i : Fin (t + 2)} (h1 : i.val = 1) :
    liftCompleteFlagSubspace L H i = L := by
  simp [liftCompleteFlagSubspace, h1]

private lemma liftCompleteFlagSubspace_of_ne {t : ℕ} (L : Submodule F V)
    (H : CompleteFlag F t (V ⧸ L)) {i : Fin (t + 2)} (h0 : i.val ≠ 0) (h1 : i.val ≠ 1) :
    liftCompleteFlagSubspace L H i = (H.subspace ⟨i.val - 1, by omega⟩).comap L.mkQ := by
  simp [liftCompleteFlagSubspace, h0, h1]

private def liftQuotCompleteFlag [FiniteDimensional F V] {t : ℕ} (L : Submodule F V)
    (hL : Module.finrank F L = 1) (H : CompleteFlag F t (V ⧸ L)) : CompleteFlag F (t + 1) V where
  subspace := liftCompleteFlagSubspace L H
  subspace_zero := rfl
  subspace_last := by
    by_cases ht : t = 0
    · subst ht
      change L = ⊤
      have hV0 : Module.finrank F (V ⧸ L) = 0 := H.finrank_ambient
      have hsum := L.finrank_quotient_add_finrank
      rw [hV0, zero_add] at hsum
      exact Submodule.eq_top_of_finrank_eq hsum
    · rw [liftCompleteFlagSubspace_of_ne L H (by simp) (by simp; omega)]
      have hlast : (⟨(Fin.last (t + 1)).val - 1, by omega⟩ : Fin (t + 1)) = Fin.last t := by
        ext; simp
      rw [hlast, H.subspace_last, Submodule.comap_top]
  mono := Fin.monotone_iff_le_succ.mpr fun m ↦ by
    have hL_le : ∀ u : Fin (t + 1), L ≤ (H.subspace u).comap L.mkQ := fun u w hw ↦ by
      have hw0 : L.mkQ w = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
      rw [Submodule.mem_comap, hw0]
      exact (H.subspace u).zero_mem
    by_cases hm0 : m.val = 0
    · rw [liftCompleteFlagSubspace_eq_bot L H (by simpa using hm0)]
      exact bot_le
    · by_cases hm1 : m.val = 1
      · rw [liftCompleteFlagSubspace_eq_line L H (by simpa using hm1),
          liftCompleteFlagSubspace_of_ne L H (by simp) (by simp [hm1])]
        exact hL_le _
      · rw [liftCompleteFlagSubspace_of_ne L H (by simpa using hm0) (by simpa using hm1),
          liftCompleteFlagSubspace_of_ne L H (by simp) (by rw [Fin.val_succ]; omega)]
        exact Submodule.comap_mono (H.mono (Fin.le_iff_val_le_val.mpr (by
          dsimp only; rw [Fin.val_castSucc, Fin.val_succ]; omega)))
  finrank_subspace i := by
    by_cases hi0 : i.val = 0
    · rw [liftCompleteFlagSubspace_eq_bot L H hi0, finrank_bot, hi0]
    · by_cases hi1 : i.val = 1
      · rw [liftCompleteFlagSubspace_eq_line L H hi1, hL, hi1]
      · rw [liftCompleteFlagSubspace_of_ne L H hi0 hi1, finrank_comap_mkQ_eq, H.finrank_subspace,
          hL]
        dsimp only
        omega

private def completeFlagSuccEquiv [FiniteDimensional F V] (t : ℕ) :
    CompleteFlag F (t + 1) V ≃
      Σ L : {L : Submodule F V // Module.finrank F L = 1}, CompleteFlag F t (V ⧸ L.1) where
  toFun G := ⟨⟨G.subspace (Fin.succ 0), G.finrank_subspace (Fin.succ 0)⟩, projQuotCompleteFlag G⟩
  invFun p := liftQuotCompleteFlag p.1.1 p.1.2 p.2
  left_inv G := by
    refine CompleteFlag.ext (funext fun i ↦ ?_)
    let L := G.subspace (Fin.succ 0)
    change liftCompleteFlagSubspace L (projQuotCompleteFlag G) i = G.subspace i
    by_cases hi0 : i.val = 0
    · rw [liftCompleteFlagSubspace_eq_bot L _ hi0, show i = 0 from Fin.ext hi0, G.subspace_zero]
    · by_cases hi1 : i.val = 1
      · rw [liftCompleteFlagSubspace_eq_line L _ hi1, show i = Fin.succ 0 from Fin.ext hi1]
      · rw [liftCompleteFlagSubspace_of_ne L _ hi0 hi1]
        have hisucc : (⟨i.val - 1, by omega⟩ : Fin (t + 1)).succ = i := by ext; simp; omega
        change ((G.subspace (⟨i.val - 1, _⟩ : Fin (t + 1)).succ).map L.mkQ).comap L.mkQ =
          G.subspace i
        have hle : L ≤ G.subspace i :=
          G.mono (by rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_zero]; omega)
        rw [hisucc, Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hle]
  right_inv := fun ⟨⟨L, hL⟩, H⟩ ↦ by
    have hG1 : (liftQuotCompleteFlag L hL H).subspace (Fin.succ 0) = L := rfl
    refine Sigma.ext (Subtype.ext hG1) (heq_of_eq (CompleteFlag.ext (funext fun m ↦ ?_)))
    change (liftCompleteFlagSubspace L H m.succ).map L.mkQ = H.subspace m
    by_cases hm0 : m.val = 0
    · have hm : m = 0 := Fin.ext hm0
      subst hm
      rw [liftCompleteFlagSubspace_eq_line L H rfl, H.subspace_zero, Submodule.eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero L).mpr hx
    · rw [liftCompleteFlagSubspace_of_ne L H (by simp) (by rw [Fin.val_succ]; omega)]
      have hidx : (⟨m.succ.val - 1, by omega⟩ : Fin (t + 1)) = m := by ext; simp
      rw [hidx, Submodule.map_comap_eq_self
        (by rw [LinearMap.range_eq_top.mpr L.mkQ_surjective]; exact le_top)]

end CompleteFlagStepEquiv

section CompleteFlagCount

/-- Over a finite division ring $F$ of cardinality $q = |F|$, the number of complete flags of
length $t$ in any $t$-dimensional left $F$-vector space $V$ is the $q$-factorial $[t]_q!$. -/
theorem CompleteFlag.natCard_eq_qFactorial {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {t : ℕ}
    (hV : Module.finrank F V = t) :
    Nat.card (CompleteFlag F t V) = QAnalogue.qFactorial (Fintype.card F) t := by
  induction t generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hV
    have huniq : Unique (CompleteFlag F 0 V) :=
      { default :=
          { subspace := fun _ ↦ ⊥
            subspace_zero := rfl
            subspace_last := Subsingleton.elim ⊥ ⊤
            mono := fun _ _ _ ↦ le_rfl
            finrank_subspace := fun i ↦ by fin_cases i; exact finrank_bot F V }
        uniq := fun G ↦ CompleteFlag.ext (funext fun _ ↦ Subsingleton.elim _ _) }
    rw [Nat.card_unique, QAnalogue.qFactorial_zero]
  | succ t ih =>
    have : Finite V := Module.finite_of_finite F
    rw [Nat.card_congr (completeFlagSuccEquiv (F := F) (V := V) t)]
    have hfib : ∀ L : {L : Submodule F V // Module.finrank F L = 1},
        Nat.card (CompleteFlag F t (V ⧸ L.1)) = QAnalogue.qFactorial (Fintype.card F) t :=
      fun L ↦ ih (by
        have hsum := L.1.finrank_quotient_add_finrank
        rw [L.2, hV] at hsum
        omega)
    rw [natCard_sigma_const (QAnalogue.qFactorial (Fintype.card F) t) hfib,
      Submodule.natCard_finrank_eq 1, Nat.card_eq_fintype_card, hV,
      qBinom_one_right, ← QAnalogue.qInt_def, mul_comm, ← QAnalogue.qFactorial_succ]

/-- Over a finite division ring $F$ of cardinality $q = |F|$, the number of complete flags in
$F^t = (\mathrm{Fin}\,t \to F)$ is $[t]_q!$. -/
theorem CompleteFlag.natCard_fin_fun (F : Type*) [DivisionRing F] [Fintype F] (t : ℕ) :
    Nat.card (CompleteFlag F t (Fin t → F)) = QAnalogue.qFactorial (Fintype.card F) t :=
  CompleteFlag.natCard_eq_qFactorial (Module.finrank_fin_fun F)

/-- For every prime power $q$ and $t \in \mathbb{N}$, the number of complete flags in
$\mathbb{F}_q^t$ (`Fin t → GaloisField.PrimePowField q hq`) is $[t]_q!$. -/
theorem CompleteFlag.natCard_primePowField_fin_fun (q : ℕ) (hq : IsPrimePow q) (t : ℕ) :
    Nat.card (CompleteFlag (GaloisField.PrimePowField q hq) t
        (Fin t → GaloisField.PrimePowField q hq)) =
      QAnalogue.qFactorial q t := by
  rw [CompleteFlag.natCard_fin_fun, GaloisField.card_primePowField]

end CompleteFlagCount

/-! ### Double-counting equivalences between complete flags and compatible subflag pairs -/

section SubflagDoubleCounting

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] {t : ℕ}

/-- Canonical equivalence decomposing a complete flag $G \in \mathrm{Fl}_t(V)$ into its even-rank
subflag $P = G_{\mathrm{even}} \in \mathcal{P}_{\mathrm{even}}(V)$ together with its compatible
odd-rank subflag $Q = G_{\mathrm{odd}} \in \mathcal{P}_{\mathrm{odd}}(V)$. -/
def CompleteFlag.equivSigmaEvenSubflagCompatible :
    CompleteFlag F t V ≃
      Σ P : EvenSubflag F t V, {Q : OddSubflag F t V // SubflagCompatible Q P} where
  toFun G :=
    ⟨⟨CompleteFlag.evenSubflag G, mem_evenSubflagSet_iff.mpr ⟨G, rfl⟩⟩,
      ⟨⟨CompleteFlag.oddSubflag G, mem_oddSubflagSet_iff.mpr ⟨G, rfl⟩⟩,
        CompleteFlag.subflagCompatible G⟩⟩
  invFun x :=
    let h := isCompleteFlag_iff.mp (subflagCompatible_iff.mp x.2.2)
    ⟨interleaveSubflags x.2.1.1 x.1.1, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  left_inv G := CompleteFlag.ext (CompleteFlag.interleaveSubflags_oddSubflag_evenSubflag G)
  right_inv := fun ⟨P, Q, hQP⟩ ↦ by
    let G : CompleteFlag F t V :=
      let h := isCompleteFlag_iff.mp (subflagCompatible_iff.mp hQP)
      ⟨interleaveSubflags Q.1 P.1, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    have hP : (⟨CompleteFlag.evenSubflag G, mem_evenSubflagSet_iff.mpr ⟨G, rfl⟩⟩ :
        EvenSubflag F t V) = P :=
      Subtype.ext (PartialFlag.ext (funext fun j ↦ by simp [G]))
    have hQ : (⟨CompleteFlag.oddSubflag G, mem_oddSubflagSet_iff.mpr ⟨G, rfl⟩⟩ :
        OddSubflag F t V) = Q :=
      Subtype.ext (PartialFlag.ext (funext fun j ↦ by simp [G]))
    exact (fun (P' : EvenSubflag F t V) (Q' : OddSubflag F t V)
        (h' : SubflagCompatible Q' P') (eP : P' = P) (eQ : Q' = Q) ↦
      (by subst eP eQ; rfl :
        (⟨P', ⟨Q', h'⟩⟩ :
          Σ P : EvenSubflag F t V, {Q : OddSubflag F t V // SubflagCompatible Q P}) =
          ⟨P, ⟨Q, hQP⟩⟩)) _ _ (CompleteFlag.subflagCompatible G) hP hQ

/-- First projection of `Module.CompleteFlag.equivSigmaEvenSubflagCompatible`. -/
@[simp, grind =]
theorem CompleteFlag.fst_equivSigmaEvenSubflagCompatible (G : CompleteFlag F t V) :
    ((CompleteFlag.equivSigmaEvenSubflagCompatible G).1 : PartialFlag F (evenRankProfile t) V) =
      CompleteFlag.evenSubflag G :=
  rfl

/-- Second projection of `Module.CompleteFlag.equivSigmaEvenSubflagCompatible`. -/
@[simp, grind =]
theorem CompleteFlag.snd_equivSigmaEvenSubflagCompatible (G : CompleteFlag F t V) :
    ((CompleteFlag.equivSigmaEvenSubflagCompatible G).2.1 : PartialFlag F (oddRankProfile t) V) =
      CompleteFlag.oddSubflag G :=
  rfl

/-- Subspace chain of `(Module.CompleteFlag.equivSigmaEvenSubflagCompatible).symm`. -/
@[simp, grind =]
theorem CompleteFlag.equivSigmaEvenSubflagCompatible_symm_subspace
    (x : Σ P : EvenSubflag F t V, {Q : OddSubflag F t V // SubflagCompatible Q P}) :
    (CompleteFlag.equivSigmaEvenSubflagCompatible.symm x).subspace =
      interleaveSubflags x.2.1.1 x.1.1 :=
  rfl

/-- Canonical equivalence decomposing a complete flag $G \in \mathrm{Fl}_t(V)$ into its odd-rank
subflag $Q = G_{\mathrm{odd}} \in \mathcal{P}_{\mathrm{odd}}(V)$ together with its compatible
even-rank subflag $P = G_{\mathrm{even}} \in \mathcal{P}_{\mathrm{even}}(V)$. -/
def CompleteFlag.equivSigmaOddSubflagCompatible :
    CompleteFlag F t V ≃
      Σ Q : OddSubflag F t V, {P : EvenSubflag F t V // SubflagCompatible Q P} where
  toFun G :=
    ⟨⟨CompleteFlag.oddSubflag G, mem_oddSubflagSet_iff.mpr ⟨G, rfl⟩⟩,
      ⟨⟨CompleteFlag.evenSubflag G, mem_evenSubflagSet_iff.mpr ⟨G, rfl⟩⟩,
        CompleteFlag.subflagCompatible G⟩⟩
  invFun x :=
    let h := isCompleteFlag_iff.mp (subflagCompatible_iff.mp x.2.2)
    ⟨interleaveSubflags x.1.1 x.2.1.1, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  left_inv G := CompleteFlag.ext (CompleteFlag.interleaveSubflags_oddSubflag_evenSubflag G)
  right_inv := fun ⟨Q, P, hQP⟩ ↦ by
    let G : CompleteFlag F t V :=
      let h := isCompleteFlag_iff.mp (subflagCompatible_iff.mp hQP)
      ⟨interleaveSubflags Q.1 P.1, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    have hQ : (⟨CompleteFlag.oddSubflag G, mem_oddSubflagSet_iff.mpr ⟨G, rfl⟩⟩ :
        OddSubflag F t V) = Q :=
      Subtype.ext (PartialFlag.ext (funext fun j ↦ by simp [G]))
    have hP : (⟨CompleteFlag.evenSubflag G, mem_evenSubflagSet_iff.mpr ⟨G, rfl⟩⟩ :
        EvenSubflag F t V) = P :=
      Subtype.ext (PartialFlag.ext (funext fun j ↦ by simp [G]))
    exact (fun (Q' : OddSubflag F t V) (P' : EvenSubflag F t V)
        (h' : SubflagCompatible Q' P') (eQ : Q' = Q) (eP : P' = P) ↦
      (by subst eQ eP; rfl :
        (⟨Q', ⟨P', h'⟩⟩ :
          Σ Q : OddSubflag F t V, {P : EvenSubflag F t V // SubflagCompatible Q P}) =
          ⟨Q, ⟨P, hQP⟩⟩)) _ _ (CompleteFlag.subflagCompatible G) hQ hP

/-- First projection of `Module.CompleteFlag.equivSigmaOddSubflagCompatible`. -/
@[simp, grind =]
theorem CompleteFlag.fst_equivSigmaOddSubflagCompatible (G : CompleteFlag F t V) :
    ((CompleteFlag.equivSigmaOddSubflagCompatible G).1 : PartialFlag F (oddRankProfile t) V) =
      CompleteFlag.oddSubflag G :=
  rfl

/-- Second projection of `Module.CompleteFlag.equivSigmaOddSubflagCompatible`. -/
@[simp, grind =]
theorem CompleteFlag.snd_equivSigmaOddSubflagCompatible (G : CompleteFlag F t V) :
    ((CompleteFlag.equivSigmaOddSubflagCompatible G).2.1 : PartialFlag F (evenRankProfile t) V) =
      CompleteFlag.evenSubflag G :=
  rfl

/-- Subspace chain of `(Module.CompleteFlag.equivSigmaOddSubflagCompatible).symm`. -/
@[simp, grind =]
theorem CompleteFlag.equivSigmaOddSubflagCompatible_symm_subspace
    (x : Σ Q : OddSubflag F t V, {P : EvenSubflag F t V // SubflagCompatible Q P}) :
    (CompleteFlag.equivSigmaOddSubflagCompatible.symm x).subspace =
      interleaveSubflags x.1.1 x.2.1.1 :=
  rfl

end SubflagDoubleCounting

/-! ### Counting compatible extensions and halved subflags in dimension $2k + 1$ -/

section HalvedFlagCounting

private lemma natCard_interval_codim_two {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {u a : Submodule F V}
    (hua : u ≤ a) {r : ℕ} (hu : Module.finrank F u = r) (ha : Module.finrank F a = r + 2) :
    Nat.card {W : Submodule F V // u ≤ W ∧ W ≤ a ∧ Module.finrank F W = r + 1} =
      Fintype.card F + 1 := by
  have heq :
      Nat.card {W : Submodule F V // u ≤ W ∧ W ≤ a ∧ Module.finrank F W = r + 1} =
        Nat.card
          {W : Submodule F V // u ≤ W ∧ W ≤ a ∧ Module.finrank F W = Module.finrank F u + 1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun W ↦ by rw [hu])
  rw [heq, Submodule.natCard_le_and_le_and_finrank_eq hua 1, Nat.card_eq_fintype_card, ha, hu,
    Nat.add_sub_cancel_left, qBinom_succ_succ, pow_one, qBinom_self, mul_one, qBinom_zero_right]

section CompatibleIntervalEquiv

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] {k : ℕ}

private def evenLowerBound (P : EvenSubflag F (2 * k + 1) V) (j : Fin k) : Submodule F V :=
  if hj : j.val = 0 then ⊥ else P.1.subspace ⟨j.val - 1, by omega⟩

private lemma evenLowerBound_of_zero (P : EvenSubflag F (2 * k + 1) V) {j : Fin k}
    (hj : j.val = 0) : evenLowerBound P j = ⊥ := by
  simp [evenLowerBound, hj]

private lemma evenLowerBound_of_ne_zero (P : EvenSubflag F (2 * k + 1) V) {j : Fin k}
    (hj : j.val ≠ 0) :
    evenLowerBound P j = P.1.subspace ⟨j.val - 1, by omega⟩ := by
  simp [evenLowerBound, hj]

private def evenUpperBound (P : EvenSubflag F (2 * k + 1) V) (j : Fin k) : Submodule F V :=
  P.1.subspace ⟨j.val, by omega⟩

private lemma evenLowerBound_le_evenUpperBound (P : EvenSubflag F (2 * k + 1) V) (j : Fin k) :
    evenLowerBound P j ≤ evenUpperBound P j := by
  by_cases hj : j.val = 0
  · rw [evenLowerBound_of_zero P hj]; exact bot_le
  · rw [evenLowerBound_of_ne_zero P hj, evenUpperBound]
    exact P.1.mono (by simp [Fin.le_iff_val_le_val])

private lemma finrank_evenLowerBound (P : EvenSubflag F (2 * k + 1) V) (j : Fin k) :
    Module.finrank F (evenLowerBound P j) = 2 * j.val := by
  by_cases hj : j.val = 0
  · rw [evenLowerBound_of_zero P hj, finrank_bot, hj, mul_zero]
  · rw [evenLowerBound_of_ne_zero P hj, P.1.finrank_subspace, evenRankProfile_apply]
    dsimp only
    omega

private lemma finrank_evenUpperBound (P : EvenSubflag F (2 * k + 1) V) (j : Fin k) :
    Module.finrank F (evenUpperBound P j) = 2 * j.val + 2 := by
  rw [evenUpperBound, P.1.finrank_subspace, evenRankProfile_apply]
  dsimp only
  omega

private abbrev EvenIntervalChoice (P : EvenSubflag F (2 * k + 1) V) (j : Fin k) : Type _ :=
  {W : Submodule F V //
    evenLowerBound P j ≤ W ∧ W ≤ evenUpperBound P j ∧ Module.finrank F W = 2 * j.val + 1}

private def evenIntervalsSubspace (P : EvenSubflag F (2 * k + 1) V)
    (W : ∀ j : Fin k, EvenIntervalChoice P j) (i : Fin (2 * k + 2)) : Submodule F V :=
  if h0 : i.val = 0 then ⊥
  else if ht : i.val < 2 * k + 1 then
    if hpar : i.val % 2 = 1 then (W ⟨i.val / 2, by omega⟩).1
    else P.1.subspace ⟨i.val / 2 - 1, by omega⟩
  else ⊤

private lemma evenIntervalsSubspace_eq_bot (P : EvenSubflag F (2 * k + 1) V)
    (W : ∀ j : Fin k, EvenIntervalChoice P j) {i : Fin (2 * k + 2)} (h0 : i.val = 0) :
    evenIntervalsSubspace P W i = ⊥ := by simp [evenIntervalsSubspace, h0]

private lemma evenIntervalsSubspace_eq_top (P : EvenSubflag F (2 * k + 1) V)
    (W : ∀ j : Fin k, EvenIntervalChoice P j) {i : Fin (2 * k + 2)}
    (h0 : i.val ≠ 0) (ht : ¬ i.val < 2 * k + 1) :
    evenIntervalsSubspace P W i = ⊤ := by simp [evenIntervalsSubspace, h0, ht]

private lemma evenIntervalsSubspace_odd (P : EvenSubflag F (2 * k + 1) V)
    (W : ∀ j : Fin k, EvenIntervalChoice P j) {i : Fin (2 * k + 2)}
    (h0 : i.val ≠ 0) (ht : i.val < 2 * k + 1) (hpar : i.val % 2 = 1) :
    evenIntervalsSubspace P W i = (W ⟨i.val / 2, by omega⟩).1 := by
  simp [evenIntervalsSubspace, h0, ht, hpar]

private lemma evenIntervalsSubspace_even (P : EvenSubflag F (2 * k + 1) V)
    (W : ∀ j : Fin k, EvenIntervalChoice P j) {i : Fin (2 * k + 2)}
    (h0 : i.val ≠ 0) (ht : i.val < 2 * k + 1) (hpar : i.val % 2 ≠ 1) :
    evenIntervalsSubspace P W i = P.1.subspace ⟨i.val / 2 - 1, by omega⟩ := by
  simp [evenIntervalsSubspace, h0, ht, hpar]

private def completeFlagOfEvenIntervals (P : EvenSubflag F (2 * k + 1) V)
    (hV : Module.finrank F V = 2 * k + 1) (W : ∀ j : Fin k, EvenIntervalChoice P j) :
    CompleteFlag F (2 * k + 1) V where
  subspace := evenIntervalsSubspace P W
  subspace_zero := evenIntervalsSubspace_eq_bot P W rfl
  subspace_last := evenIntervalsSubspace_eq_top P W (by simp) (by simp)
  mono := Fin.monotone_iff_le_succ.mpr fun m ↦ by
    by_cases hm0 : m.val = 0
    · rw [evenIntervalsSubspace_eq_bot P W (by simpa using hm0)]; exact bot_le
    · by_cases hml : m.val = 2 * k
      · rw [evenIntervalsSubspace_eq_top P W (i := m.succ) (by simp) (by simp [hml])]
        exact le_top
      · have hm_lt : m.val < 2 * k := by have := m.isLt; omega
        have hm_cs : m.castSucc.val = m.val := rfl
        have hm_s : m.succ.val = m.val + 1 := rfl
        by_cases hpar : m.val % 2 = 1
        · rw [evenIntervalsSubspace_odd P W (i := m.castSucc) (by simpa using hm0)
              (by simp; omega) (by simpa using hpar),
            evenIntervalsSubspace_even P W (i := m.succ) (by simp) (by simp; omega)
              (by rw [hm_s]; omega)]
          have hidx : (⟨m.succ.val / 2 - 1, by omega⟩ : Fin ((2 * k + 1 - 1) / 2)) =
              ⟨m.castSucc.val / 2, by omega⟩ := by ext; dsimp only; rw [hm_s, hm_cs]; omega
          rw [hidx]
          exact (W ⟨m.castSucc.val / 2, by omega⟩).2.2.1
        · rw [evenIntervalsSubspace_even P W (i := m.castSucc) (by simpa using hm0)
              (by simp; omega) (by simpa using hpar),
            evenIntervalsSubspace_odd P W (i := m.succ) (by simp) (by simp; omega)
              (by rw [hm_s]; omega)]
          have hlow : evenLowerBound P ⟨m.succ.val / 2, by omega⟩ =
              P.1.subspace ⟨m.castSucc.val / 2 - 1, by omega⟩ := by
            rw [evenLowerBound_of_ne_zero P (by dsimp only; rw [hm_s]; omega)]
            congr 1; ext; dsimp only; rw [hm_s, hm_cs]; omega
          exact hlow ▸ (W ⟨m.succ.val / 2, by omega⟩).2.1
  finrank_subspace i := by
    by_cases h0 : i.val = 0
    · rw [evenIntervalsSubspace_eq_bot P W h0, finrank_bot, h0]
    · by_cases ht : i.val < 2 * k + 1
      · by_cases hpar : i.val % 2 = 1
        · rw [evenIntervalsSubspace_odd P W h0 ht hpar, (W ⟨i.val / 2, by omega⟩).2.2.2]
          dsimp only; omega
        · rw [evenIntervalsSubspace_even P W h0 ht hpar, P.1.finrank_subspace,
            evenRankProfile_apply]
          dsimp only; omega
      · have hi : i.val = 2 * k + 1 := by have := i.isLt; omega
        rw [evenIntervalsSubspace_eq_top P W h0 ht, finrank_top, hV, hi]

private lemma completeFlagOfEvenIntervals_subspace (P : EvenSubflag F (2 * k + 1) V)
    (hV : Module.finrank F V = 2 * k + 1) (W : ∀ j : Fin k, EvenIntervalChoice P j) :
    (completeFlagOfEvenIntervals P hV W).subspace = evenIntervalsSubspace P W := rfl

private noncomputable def compatibleOddEquivPi (P : EvenSubflag F (2 * k + 1) V) :
    {Q : OddSubflag F (2 * k + 1) V // SubflagCompatible Q P} ≃
      ∀ j : Fin k, EvenIntervalChoice P j where
  toFun := fun ⟨Q, hQP⟩ j ↦
    ⟨Q.1.subspace ⟨j.val, by omega⟩, by
      obtain ⟨G, hGQ, hGP⟩ := subflagCompatible_iff_exists_completeFlag.mp hQP
      have hsubQ : Q.1.subspace ⟨j.val, by omega⟩ =
          G.subspace (oddRankIndex (2 * k + 1) ⟨j.val, by omega⟩) := by
        rw [← hGQ, CompleteFlag.oddSubflag_subspace]
      refine ⟨?_, ?_, ?_⟩
      · by_cases hj : j.val = 0
        · rw [evenLowerBound_of_zero P hj]; exact bot_le
        · rw [evenLowerBound_of_ne_zero P hj, ← hGP, CompleteFlag.evenSubflag_subspace, hsubQ]
          exact G.mono (by simp [Fin.le_iff_val_le_val]; omega)
      · rw [evenUpperBound, ← hGP, CompleteFlag.evenSubflag_subspace, hsubQ]
        exact G.mono (by simp [Fin.le_iff_val_le_val])
      · rw [Q.1.finrank_subspace, oddRankProfile_apply]⟩
  invFun W :=
    let F₀ := (mem_evenSubflagSet_iff.mp P.2).choose
    let G := completeFlagOfEvenIntervals P F₀.finrank_ambient W
    have hGeven : CompleteFlag.evenSubflag G = P.1 :=
      PartialFlag.ext (funext fun j ↦ by
        rw [CompleteFlag.evenSubflag_subspace, completeFlagOfEvenIntervals_subspace,
          evenIntervalsSubspace_even P W (by simp) (by simp; omega) (by simp)]
        congr 1; ext; simp)
    ⟨⟨CompleteFlag.oddSubflag G, mem_oddSubflagSet_iff.mpr ⟨G, rfl⟩⟩,
      subflagCompatible_iff_exists_completeFlag.mpr ⟨G, rfl, hGeven⟩⟩
  left_inv := fun ⟨Q, _⟩ ↦ by
    refine Subtype.ext (Subtype.ext (PartialFlag.ext (funext fun j ↦ ?_)))
    dsimp only
    rw [CompleteFlag.oddSubflag_subspace, completeFlagOfEvenIntervals_subspace,
      evenIntervalsSubspace_odd P _ (by simp) (by simp; omega) (by simp)]
    dsimp only; congr 1; ext; simp; omega
  right_inv W := by
    funext j
    refine Subtype.ext ?_
    dsimp only
    rw [CompleteFlag.oddSubflag_subspace, completeFlagOfEvenIntervals_subspace,
      evenIntervalsSubspace_odd P W (by simp) (by simp) (by simp)]
    exact congrArg (fun idx : Fin k ↦ (W idx).1) (Fin.ext (by simp; omega))

private def oddLowerBound (Q : OddSubflag F (2 * k + 1) V) (j : Fin k) : Submodule F V :=
  Q.1.subspace ⟨j.val, by omega⟩

private def oddUpperBound (Q : OddSubflag F (2 * k + 1) V) (j : Fin k) : Submodule F V :=
  if hj : j.val + 1 < k then Q.1.subspace ⟨j.val + 1, by omega⟩ else ⊤

private lemma oddUpperBound_of_lt (Q : OddSubflag F (2 * k + 1) V) {j : Fin k}
    (hj : j.val + 1 < k) : oddUpperBound Q j = Q.1.subspace ⟨j.val + 1, by omega⟩ := by
  simp [oddUpperBound, hj]

private lemma oddUpperBound_of_not_lt (Q : OddSubflag F (2 * k + 1) V) {j : Fin k}
    (hj : ¬ j.val + 1 < k) : oddUpperBound Q j = ⊤ := by simp [oddUpperBound, hj]

private lemma oddLowerBound_le_oddUpperBound (Q : OddSubflag F (2 * k + 1) V) (j : Fin k) :
    oddLowerBound Q j ≤ oddUpperBound Q j := by
  by_cases hj : j.val + 1 < k
  · rw [oddLowerBound, oddUpperBound_of_lt Q hj]
    exact Q.1.mono (by simp [Fin.le_iff_val_le_val])
  · rw [oddUpperBound_of_not_lt Q hj]; exact le_top

private lemma finrank_oddLowerBound (Q : OddSubflag F (2 * k + 1) V) (j : Fin k) :
    Module.finrank F (oddLowerBound Q j) = 2 * j.val + 1 := by
  rw [oddLowerBound, Q.1.finrank_subspace, oddRankProfile_apply]

private lemma finrank_oddUpperBound (Q : OddSubflag F (2 * k + 1) V) (j : Fin k) :
    Module.finrank F (oddUpperBound Q j) = 2 * j.val + 3 := by
  obtain ⟨F₀, _⟩ := mem_oddSubflagSet_iff.mp Q.2
  by_cases hj : j.val + 1 < k
  · rw [oddUpperBound_of_lt Q hj, Q.1.finrank_subspace, oddRankProfile_apply]; dsimp only; omega
  · rw [oddUpperBound_of_not_lt Q hj, finrank_top, F₀.finrank_ambient]; have := j.isLt; omega

private abbrev OddIntervalChoice (Q : OddSubflag F (2 * k + 1) V) (j : Fin k) : Type _ :=
  {W : Submodule F V //
    oddLowerBound Q j ≤ W ∧ W ≤ oddUpperBound Q j ∧ Module.finrank F W = 2 * j.val + 2}

private def oddIntervalsSubspace (Q : OddSubflag F (2 * k + 1) V)
    (W : ∀ j : Fin k, OddIntervalChoice Q j) (i : Fin (2 * k + 2)) : Submodule F V :=
  if h0 : i.val = 0 then ⊥
  else if ht : i.val < 2 * k + 1 then
    if hpar : i.val % 2 = 1 then Q.1.subspace ⟨i.val / 2, by omega⟩
    else (W ⟨i.val / 2 - 1, by omega⟩).1
  else ⊤

private lemma oddIntervalsSubspace_eq_bot (Q : OddSubflag F (2 * k + 1) V)
    (W : ∀ j : Fin k, OddIntervalChoice Q j) {i : Fin (2 * k + 2)} (h0 : i.val = 0) :
    oddIntervalsSubspace Q W i = ⊥ := by simp [oddIntervalsSubspace, h0]

private lemma oddIntervalsSubspace_eq_top (Q : OddSubflag F (2 * k + 1) V)
    (W : ∀ j : Fin k, OddIntervalChoice Q j) {i : Fin (2 * k + 2)}
    (h0 : i.val ≠ 0) (ht : ¬ i.val < 2 * k + 1) :
    oddIntervalsSubspace Q W i = ⊤ := by simp [oddIntervalsSubspace, h0, ht]

private lemma oddIntervalsSubspace_odd (Q : OddSubflag F (2 * k + 1) V)
    (W : ∀ j : Fin k, OddIntervalChoice Q j) {i : Fin (2 * k + 2)}
    (h0 : i.val ≠ 0) (ht : i.val < 2 * k + 1) (hpar : i.val % 2 = 1) :
    oddIntervalsSubspace Q W i = Q.1.subspace ⟨i.val / 2, by omega⟩ := by
  simp [oddIntervalsSubspace, h0, ht, hpar]

private lemma oddIntervalsSubspace_even (Q : OddSubflag F (2 * k + 1) V)
    (W : ∀ j : Fin k, OddIntervalChoice Q j) {i : Fin (2 * k + 2)}
    (h0 : i.val ≠ 0) (ht : i.val < 2 * k + 1) (hpar : i.val % 2 ≠ 1) :
    oddIntervalsSubspace Q W i = (W ⟨i.val / 2 - 1, by omega⟩).1 := by
  simp [oddIntervalsSubspace, h0, ht, hpar]

private def completeFlagOfOddIntervals (Q : OddSubflag F (2 * k + 1) V)
    (hV : Module.finrank F V = 2 * k + 1) (W : ∀ j : Fin k, OddIntervalChoice Q j) :
    CompleteFlag F (2 * k + 1) V where
  subspace := oddIntervalsSubspace Q W
  subspace_zero := oddIntervalsSubspace_eq_bot Q W rfl
  subspace_last := oddIntervalsSubspace_eq_top Q W (by simp) (by simp)
  mono := Fin.monotone_iff_le_succ.mpr fun m ↦ by
    by_cases hm0 : m.val = 0
    · rw [oddIntervalsSubspace_eq_bot Q W (by simpa using hm0)]; exact bot_le
    · by_cases hml : m.val = 2 * k
      · rw [oddIntervalsSubspace_eq_top Q W (i := m.succ) (by simp) (by simp [hml])]
        exact le_top
      · have hm_lt : m.val < 2 * k := by have := m.isLt; omega
        have hm_cs : m.castSucc.val = m.val := rfl
        have hm_s : m.succ.val = m.val + 1 := rfl
        by_cases hpar : m.val % 2 = 1
        · rw [oddIntervalsSubspace_odd Q W (i := m.castSucc) (by simpa using hm0)
              (by simp; omega) (by simpa using hpar),
            oddIntervalsSubspace_even Q W (i := m.succ) (by simp) (by simp; omega)
              (by rw [hm_s]; omega)]
          have hlow : oddLowerBound Q ⟨m.succ.val / 2 - 1, by omega⟩ =
              Q.1.subspace ⟨m.castSucc.val / 2, by omega⟩ := by
            rw [oddLowerBound]
            congr 1; ext; dsimp only; rw [hm_s, hm_cs]; omega
          exact hlow ▸ (W ⟨m.succ.val / 2 - 1, by omega⟩).2.1
        · rw [oddIntervalsSubspace_even Q W (i := m.castSucc) (by simpa using hm0)
              (by simp; omega) (by simpa using hpar),
            oddIntervalsSubspace_odd Q W (i := m.succ) (by simp) (by simp; omega)
              (by rw [hm_s]; omega)]
          have hupp : oddUpperBound Q ⟨m.castSucc.val / 2 - 1, by omega⟩ =
              Q.1.subspace ⟨m.succ.val / 2, by omega⟩ := by
            rw [oddUpperBound_of_lt Q (by dsimp only; rw [hm_cs]; omega)]
            congr 1; ext; dsimp only; rw [hm_cs, hm_s]; omega
          exact hupp ▸ (W ⟨m.castSucc.val / 2 - 1, by omega⟩).2.2.1
  finrank_subspace i := by
    by_cases h0 : i.val = 0
    · rw [oddIntervalsSubspace_eq_bot Q W h0, finrank_bot, h0]
    · by_cases ht : i.val < 2 * k + 1
      · by_cases hpar : i.val % 2 = 1
        · rw [oddIntervalsSubspace_odd Q W h0 ht hpar, Q.1.finrank_subspace, oddRankProfile_apply]
          dsimp only; omega
        · rw [oddIntervalsSubspace_even Q W h0 ht hpar, (W ⟨i.val / 2 - 1, by omega⟩).2.2.2]
          dsimp only; omega
      · have hi : i.val = 2 * k + 1 := by have := i.isLt; omega
        rw [oddIntervalsSubspace_eq_top Q W h0 ht, finrank_top, hV, hi]

private lemma completeFlagOfOddIntervals_subspace (Q : OddSubflag F (2 * k + 1) V)
    (hV : Module.finrank F V = 2 * k + 1) (W : ∀ j : Fin k, OddIntervalChoice Q j) :
    (completeFlagOfOddIntervals Q hV W).subspace = oddIntervalsSubspace Q W := rfl

private noncomputable def compatibleEvenEquivPi (Q : OddSubflag F (2 * k + 1) V) :
    {P : EvenSubflag F (2 * k + 1) V // SubflagCompatible Q P} ≃
      ∀ j : Fin k, OddIntervalChoice Q j where
  toFun := fun ⟨P, hQP⟩ j ↦
    ⟨P.1.subspace ⟨j.val, by omega⟩, by
      obtain ⟨G, hGQ, hGP⟩ := subflagCompatible_iff_exists_completeFlag.mp hQP
      have hsubP : P.1.subspace ⟨j.val, by omega⟩ =
          G.subspace (evenRankIndex (2 * k + 1) ⟨j.val, by omega⟩) := by
        rw [← hGP, CompleteFlag.evenSubflag_subspace]
      refine ⟨?_, ?_, ?_⟩
      · rw [oddLowerBound, ← hGQ, CompleteFlag.oddSubflag_subspace, hsubP]
        exact G.mono (by simp [Fin.le_iff_val_le_val])
      · by_cases hj : j.val + 1 < k
        · rw [oddUpperBound_of_lt Q hj, ← hGQ, CompleteFlag.oddSubflag_subspace, hsubP]
          exact G.mono (by simp [Fin.le_iff_val_le_val])
        · rw [oddUpperBound_of_not_lt Q hj]; exact le_top
      · rw [P.1.finrank_subspace, evenRankProfile_apply]; dsimp only; omega⟩
  invFun W :=
    let F₀ := (mem_oddSubflagSet_iff.mp Q.2).choose
    let G := completeFlagOfOddIntervals Q F₀.finrank_ambient W
    have hGodd : CompleteFlag.oddSubflag G = Q.1 :=
      PartialFlag.ext (funext fun j ↦ by
        rw [CompleteFlag.oddSubflag_subspace, completeFlagOfOddIntervals_subspace,
          oddIntervalsSubspace_odd Q W (by simp) (by simp; omega) (by simp)]
        congr 1; ext; simp; omega)
    ⟨⟨CompleteFlag.evenSubflag G, mem_evenSubflagSet_iff.mpr ⟨G, rfl⟩⟩,
      subflagCompatible_iff_exists_completeFlag.mpr ⟨G, hGodd, rfl⟩⟩
  left_inv := fun ⟨P, _⟩ ↦ by
    refine Subtype.ext (Subtype.ext (PartialFlag.ext (funext fun j ↦ ?_)))
    dsimp only
    rw [CompleteFlag.evenSubflag_subspace, completeFlagOfOddIntervals_subspace,
      oddIntervalsSubspace_even Q _ (by simp) (by simp; omega) (by simp)]
    dsimp only; congr 1; ext; simp
  right_inv W := by
    funext j
    refine Subtype.ext ?_
    dsimp only
    rw [CompleteFlag.evenSubflag_subspace, completeFlagOfOddIntervals_subspace,
      oddIntervalsSubspace_even Q W (by simp) (by simp) (by simp)]
    exact congrArg (fun idx : Fin k ↦ (W idx).1) (Fin.ext (by simp))

end CompatibleIntervalEquiv

section SubflagNatCard

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] {k : ℕ}

/-- Over a finite division ring $F$ of cardinality $q = |F|$, every even-rank partial subflag
$P \in \mathcal{P}_{\mathrm{even}}(V)$ of length-parameter $2k + 1$ admits $(q + 1)^k$ compatible
odd-rank partial subflags $Q \in \mathcal{P}_{\mathrm{odd}}(V)$. -/
theorem EvenSubflag.natCard_compatible_oddSubflag (P : EvenSubflag F (2 * k + 1) V) :
    Nat.card {Q : OddSubflag F (2 * k + 1) V // SubflagCompatible Q P} =
      (Fintype.card F + 1) ^ k := by
  obtain ⟨F₀, _⟩ := mem_evenSubflagSet_iff.mp P.2
  have : FiniteDimensional F V := F₀.finiteDimensional_ambient
  rw [Nat.card_congr (compatibleOddEquivPi P), Nat.card_pi]
  have hfac : ∀ j : Fin k,
      Nat.card
        {W : Submodule F V //
          evenLowerBound P j ≤ W ∧ W ≤ evenUpperBound P j ∧
            Module.finrank F W = 2 * j.val + 1} =
        Fintype.card F + 1 :=
    fun j ↦ natCard_interval_codim_two (evenLowerBound_le_evenUpperBound P j)
      (finrank_evenLowerBound P j) (finrank_evenUpperBound P j)
  rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_const, Finset.card_fin]

/-- Over a finite division ring $F$ of cardinality $q = |F|$, every odd-rank partial subflag
$Q \in \mathcal{P}_{\mathrm{odd}}(V)$ of length-parameter $2k + 1$ admits $(q + 1)^k$ compatible
even-rank partial subflags $P \in \mathcal{P}_{\mathrm{even}}(V)$. -/
theorem OddSubflag.natCard_compatible_evenSubflag (Q : OddSubflag F (2 * k + 1) V) :
    Nat.card {P : EvenSubflag F (2 * k + 1) V // SubflagCompatible Q P} =
      (Fintype.card F + 1) ^ k := by
  obtain ⟨F₀, _⟩ := mem_oddSubflagSet_iff.mp Q.2
  have : FiniteDimensional F V := F₀.finiteDimensional_ambient
  rw [Nat.card_congr (compatibleEvenEquivPi Q), Nat.card_pi]
  have hfac : ∀ j : Fin k,
      Nat.card
        {W : Submodule F V //
          oddLowerBound Q j ≤ W ∧ W ≤ oddUpperBound Q j ∧
            Module.finrank F W = (2 * j.val + 1) + 1} =
        Fintype.card F + 1 :=
    fun j ↦ natCard_interval_codim_two (oddLowerBound_le_oddUpperBound Q j)
      (finrank_oddLowerBound Q j) (finrank_oddUpperBound Q j)
  rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_const, Finset.card_fin]

/-- Double-counting identity for even-rank partial subflags in a $(2k + 1)$-dimensional vector
space $V$ over a finite division ring $F$ of cardinality $q = |F|$:
$|\mathcal{P}_{\mathrm{even}}(V)| (q + 1)^k = [2k + 1]_q!$. -/
theorem EvenSubflag.natCard_mul_pow (hV : Module.finrank F V = 2 * k + 1) :
    Nat.card (EvenSubflag F (2 * k + 1) V) * (Fintype.card F + 1) ^ k =
      QAnalogue.qFactorial (Fintype.card F) (2 * k + 1) := by
  have : FiniteDimensional F V := FiniteDimensional.of_finrank_eq_succ hV
  rw [← CompleteFlag.natCard_eq_qFactorial hV,
    Nat.card_congr CompleteFlag.equivSigmaEvenSubflagCompatible,
    natCard_sigma_const ((Fintype.card F + 1) ^ k) EvenSubflag.natCard_compatible_oddSubflag]

/-- Double-counting identity for odd-rank partial subflags in a $(2k + 1)$-dimensional vector
space $V$ over a finite division ring $F$ of cardinality $q = |F|$:
$|\mathcal{P}_{\mathrm{odd}}(V)| (q + 1)^k = [2k + 1]_q!$. -/
theorem OddSubflag.natCard_mul_pow (hV : Module.finrank F V = 2 * k + 1) :
    Nat.card (OddSubflag F (2 * k + 1) V) * (Fintype.card F + 1) ^ k =
      QAnalogue.qFactorial (Fintype.card F) (2 * k + 1) := by
  have : FiniteDimensional F V := FiniteDimensional.of_finrank_eq_succ hV
  rw [← CompleteFlag.natCard_eq_qFactorial hV,
    Nat.card_congr CompleteFlag.equivSigmaOddSubflagCompatible,
    natCard_sigma_const ((Fintype.card F + 1) ^ k) OddSubflag.natCard_compatible_evenSubflag]

/-- In a $(2k + 1)$-dimensional left vector space $V$ over a finite division ring $F$ of
cardinality $q = |F|$, the number of even-rank partial subflags $\mathcal{P}_{\mathrm{even}}(V)$
equals $N_q = [2k + 1]_q! / (q + 1)^k$ (`QAnalogue.halvedFlagOrderFormula k q`). -/
theorem EvenSubflag.natCard_eq_halvedFlagOrderFormula (hV : Module.finrank F V = 2 * k + 1) :
    Nat.card (EvenSubflag F (2 * k + 1) V) =
      QAnalogue.halvedFlagOrderFormula k (Fintype.card F) :=
  Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Nat.succ_pos _))
    ((EvenSubflag.natCard_mul_pow hV).trans
      (QAnalogue.halvedFlagOrderFormula_mul_pow k (Fintype.card F)).symm)

/-- In a $(2k + 1)$-dimensional left vector space $V$ over a finite division ring $F$ of
cardinality $q = |F|$, the number of odd-rank partial subflags $\mathcal{P}_{\mathrm{odd}}(V)$
equals $N_q = [2k + 1]_q! / (q + 1)^k$ (`QAnalogue.halvedFlagOrderFormula k q`). -/
theorem OddSubflag.natCard_eq_halvedFlagOrderFormula (hV : Module.finrank F V = 2 * k + 1) :
    Nat.card (OddSubflag F (2 * k + 1) V) =
      QAnalogue.halvedFlagOrderFormula k (Fintype.card F) :=
  Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Nat.succ_pos _))
    ((OddSubflag.natCard_mul_pow hV).trans
      (QAnalogue.halvedFlagOrderFormula_mul_pow k (Fintype.card F)).symm)

end SubflagNatCard

/-- Over a finite division ring $F$ of cardinality $q = |F|$, the number of even-rank partial
subflags in $F^{2k + 1}$ is $N_q = [2k + 1]_q! / (q + 1)^k$. -/
theorem EvenSubflag.natCard_fin_fun (F : Type*) [DivisionRing F] [Fintype F] (k : ℕ) :
    Nat.card (EvenSubflag F (2 * k + 1) (Fin (2 * k + 1) → F)) =
      QAnalogue.halvedFlagOrderFormula k (Fintype.card F) :=
  EvenSubflag.natCard_eq_halvedFlagOrderFormula (Module.finrank_fin_fun F)

/-- Over a finite division ring $F$ of cardinality $q = |F|$, the number of odd-rank partial
subflags in $F^{2k + 1}$ is $N_q = [2k + 1]_q! / (q + 1)^k$. -/
theorem OddSubflag.natCard_fin_fun (F : Type*) [DivisionRing F] [Fintype F] (k : ℕ) :
    Nat.card (OddSubflag F (2 * k + 1) (Fin (2 * k + 1) → F)) =
      QAnalogue.halvedFlagOrderFormula k (Fintype.card F) :=
  OddSubflag.natCard_eq_halvedFlagOrderFormula (Module.finrank_fin_fun F)

/-- For every prime power $q$ and $k \in \mathbb{N}$, the number of even-rank partial subflags in
$\mathbb{F}_q^{2k + 1}$ (`Fin (2 * k + 1) → GaloisField.PrimePowField q hq`) is
$N_q = [2k + 1]_q! / (q + 1)^k$. -/
theorem EvenSubflag.natCard_primePowField_fin_fun (q : ℕ) (hq : IsPrimePow q) (k : ℕ) :
    Nat.card (EvenSubflag (GaloisField.PrimePowField q hq) (2 * k + 1)
        (Fin (2 * k + 1) → GaloisField.PrimePowField q hq)) =
      QAnalogue.halvedFlagOrderFormula k q := by
  rw [EvenSubflag.natCard_fin_fun, GaloisField.card_primePowField]

/-- For every prime power $q$ and $k \in \mathbb{N}$, the number of odd-rank partial subflags in
$\mathbb{F}_q^{2k + 1}$ (`Fin (2 * k + 1) → GaloisField.PrimePowField q hq`) is
$N_q = [2k + 1]_q! / (q + 1)^k$. -/
theorem OddSubflag.natCard_primePowField_fin_fun (q : ℕ) (hq : IsPrimePow q) (k : ℕ) :
    Nat.card (OddSubflag (GaloisField.PrimePowField q hq) (2 * k + 1)
        (Fin (2 * k + 1) → GaloisField.PrimePowField q hq)) =
      QAnalogue.halvedFlagOrderFormula k q := by
  rw [OddSubflag.natCard_fin_fun, GaloisField.card_primePowField]

end HalvedFlagCounting

end Module

end Papers.arxiv_2608_03965
