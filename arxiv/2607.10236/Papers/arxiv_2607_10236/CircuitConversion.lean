module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Jayalal Sarma, "On $CC^0$
   Lower Bounds for AND via Torus Polynomials", arXiv:2607.10236,
   https://arxiv.org/abs/2607.10236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10236.LayeredApprox
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conversion from `CC^0` Circuits to Layered Modular Circuits and Size Lower Bounds

This module formalizes the symmetry-preserving transformation from DAG `ModularCircuit`s to
`LayeredModularCircuit`s (Lemma 3.2), the symmetric torus polynomial existence theorem for `CC^0`
(Lemma 3.1), the exponential/superpolynomial size lower bounds for symmetric and nested-block
symmetric `CC^0` circuits computing `AND_n` (Theorem 1.1, Theorem 3.1, and Open Problem 2), and the
linear-modulus symmetric layered circuit for `MOD_m` (Lemma 5.1) from Krishan and Sarma
(`arXiv:2607.10236`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2607_10236.ModularCircuit.canonicalLevel`: automorphism-invariant topological
  depth of `.modGate` nodes bounded by `C.depth`.
* `Papers.arxiv_2607_10236.CC0LayeredNode`, `Papers.arxiv_2607_10236.cc0ToLayered`: canonical
  symmetry-preserving layered prime-power circuit equivalent to a `CC^0[m]` circuit (Lemma 3.2).
* `Papers.arxiv_2607_10236.cc0ModFactor`, `Papers.arxiv_2607_10236.cc0LayeredDepth`,
  `Papers.arxiv_2607_10236.cc0LayeredSizeBound`, `Papers.arxiv_2607_10236.cc0TorusDegreeBound`:
  explicit parameter bounds for the layered conversion and induced torus polynomial.

## Main results

* `Papers.arxiv_2607_10236.exists_layered_of_cc0`: Lemma 3.2.
* `Papers.arxiv_2607_10236.sym_cc0_exists_sym_torus_approx`: Lemma 3.1.
* `Papers.arxiv_2607_10236.sym_cc0_size_lb_and`,
  `Papers.arxiv_2607_10236.pure_sym_cc0_size_lb_and`,
  `Papers.arxiv_2607_10236.sym_cc0_not_poly_size_and`: Theorem 1.1.
* `Papers.arxiv_2607_10236.cc0_size_lb_and_of_collapsesToSym`: Open Problem 2
  (`main.tex:677-689`).
* `Papers.arxiv_2607_10236.nested_block_sym_cc0_size_lb_and`: Theorem 3.1.
* `Papers.arxiv_2607_10236.modm_exists_sym_layered_circuit`: Lemma 5.1.

## References

* Vaibhav Krishan and Jayalal Sarma, *On $CC^0$ Lower Bounds for AND via Torus Polynomials*,
  `arXiv:2607.10236` (2026).
-/

public section

namespace Papers.arxiv_2607_10236

open Finset
open scoped BigOperators

/-! ### 1. Prime-power Chinese Remainder decomposition and De Morgan fresh-prime block -/

/-- Modulus factor `m * (euclidPrimeSeq r r) ^ 2 = O_r(m)` per DAG level when decomposing `MOD_m`
(`r = #m.primeFactors`) into prime-power layers plus two fresh-prime De Morgan `AND` layers. -/
@[expose] def cc0ModFactor (m : ℕ) : ℕ :=
  let r := #m.primeFactors
  m * (euclidPrimeSeq r r) ^ 2

/-- Modular depth `(#m.primeFactors + 2) * h = O_m(h)` of the converted layered circuit. -/
@[expose] def cc0LayeredDepth (m h : ℕ) : ℕ :=
  (#m.primeFactors + 2) * h

/-- Size upper bound `(2 * #m.primeFactors + 2) * s = O_m(s)` of the converted layered circuit. -/
@[expose] def cc0LayeredSizeBound (m s : ℕ) : ℕ :=
  (2 * #m.primeFactors + 2) * s

/-- Degree upper bound `(log s)^{O_{m, d₀}(h)}` of the canonical torus polynomial of a `CC^0[m]`
circuit with bottom `AND` fan-in `d₀`, depth `h`, `n` inputs, and size `s`. -/
@[expose] def cc0TorusDegreeBound (m d₀ h n s : ℕ) : ℕ :=
  max 1 d₀ * (cc0ModFactor m) ^ h * (1 + layeredTorusErrExp n) *
    (256 * (Nat.log 2 (cc0LayeredSizeBound m s + 4) + 2)) ^ (cc0LayeredDepth m h)

private theorem card_primeFactors_pos {m : ℕ} (hm : 2 ≤ m) : 1 ≤ #m.primeFactors :=
  Finset.card_pos.2 ⟨m.minFac,
    Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩⟩

private noncomputable def modPrimeEquiv (m : ℕ) : Fin #m.primeFactors ≃ m.primeFactors :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe m.primeFactors)).symm

private noncomputable def modPrimePowVec (m : ℕ) (t : Fin #m.primeFactors) : ℕ :=
  (modPrimeEquiv m t).1 ^ (m.factorization (modPrimeEquiv m t).1)

private theorem prime_modPrimeEquiv (m : ℕ) (t : Fin #m.primeFactors) :
    (modPrimeEquiv m t).1.Prime :=
  (Nat.mem_primeFactors.1 (modPrimeEquiv m t).2).1

private theorem isPrimePow_modPrimePowVec {m : ℕ} (hm : 2 ≤ m) (t : Fin #m.primeFactors) :
    IsPrimePow (modPrimePowVec m t) := by
  unfold modPrimePowVec
  have hp := prime_modPrimeEquiv m t
  have hdvd : (modPrimeEquiv m t).1 ∣ m := (Nat.mem_primeFactors.1 (modPrimeEquiv m t).2).2.1
  have hk : 1 ≤ m.factorization (modPrimeEquiv m t).1 :=
    (hp.dvd_iff_one_le_factorization (by omega)).1 hdvd
  exact hp.isPrimePow.pow (by omega)

private theorem minFac_modPrimePowVec {m : ℕ} (hm : 2 ≤ m) (t : Fin #m.primeFactors) :
    (modPrimePowVec m t).minFac = (modPrimeEquiv m t).1 := by
  have hpp := isPrimePow_modPrimePowVec hm t
  have hmin : (modPrimePowVec m t).minFac.Prime := Nat.minFac_prime hpp.ne_one
  have hp := prime_modPrimeEquiv m t
  have hdvd : (modPrimePowVec m t).minFac ∣
      (modPrimeEquiv m t).1 ^ (m.factorization (modPrimeEquiv m t).1) :=
    Nat.minFac_dvd _
  exact ((hp.dvd_iff_eq hmin.ne_one).1 (hmin.dvd_of_dvd_pow hdvd)).symm

private theorem prod_modPrimePowVec {m : ℕ} (hm : 2 ≤ m) :
    (∏ t : Fin #m.primeFactors, modPrimePowVec m t) = m := by
  unfold modPrimePowVec
  have h1 : (∏ t : Fin #m.primeFactors,
      (modPrimeEquiv m t).1 ^ (m.factorization (modPrimeEquiv m t).1)) =
      ∏ p : m.primeFactors, p.1 ^ (m.factorization p.1) :=
    Equiv.prod_comp (modPrimeEquiv m) (fun p => p.1 ^ (m.factorization p.1))
  rw [h1, Finset.prod_coe_sort m.primeFactors (fun p => p ^ (m.factorization p))]
  exact (Nat.prod_factorization_eq_prod_primeFactors (· ^ ·)).symm.trans
    (Nat.prod_factorization_pow_eq_self (by omega))

private theorem dvd_iff_forall_modPrimePowVec_dvd {m : ℕ} (hm : 2 ≤ m) (w : ℕ) :
    m ∣ w ↔ ∀ t : Fin #m.primeFactors, modPrimePowVec m t ∣ w := by
  refine ⟨fun hmw t => ?_, fun hall => ?_⟩
  · have hdvd_m : modPrimePowVec m t ∣ m := Nat.ordProj_dvd m (modPrimeEquiv m t).1
    exact hdvd_m.trans hmw
  · rcases eq_or_ne w 0 with rfl | hw
    · exact dvd_zero m
    · refine (Nat.factorization_prime_le_iff_dvd (by omega) hw).1 fun p hp => ?_
      by_cases hp_mem : p ∈ m.primeFactors
      · let t : Fin #m.primeFactors := (modPrimeEquiv m).symm ⟨p, hp_mem⟩
        have ht : (modPrimeEquiv m t).1 = p := by
          simp [t]
        have hdvd_t := hall t
        unfold modPrimePowVec at hdvd_t
        rw [ht] at hdvd_t
        exact (hp.pow_dvd_iff_le_factorization hw).1 hdvd_t
      · have hnot_dvd : ¬ p ∣ m := fun hpm =>
          hp_mem (Nat.mem_primeFactors.2 ⟨hp, hpm, by omega⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hnot_dvd]
        exact Nat.zero_le _

private noncomputable def blockLayerMod (m : ℕ) (i : Fin (#m.primeFactors + 2)) : ℕ :=
  if hi : i.1 < #m.primeFactors then
    modPrimePowVec m ⟨i.1, hi⟩
  else
    freshPrimeAvoiding #m.primeFactors m.primeFactors le_rfl

private theorem isPrimePow_blockLayerMod {m : ℕ} (hm : 2 ≤ m) (i : Fin (#m.primeFactors + 2)) :
    IsPrimePow (blockLayerMod m i) := by
  unfold blockLayerMod
  split_ifs with hi
  · exact isPrimePow_modPrimePowVec hm ⟨i.1, hi⟩
  · exact (freshPrimeAvoiding_spec #m.primeFactors m.primeFactors le_rfl).1.isPrimePow

private theorem distinct_primes_blockLayerMod {m : ℕ} (hm : 2 ≤ m)
    (i j : Fin (#m.primeFactors + 2)) (hne : blockLayerMod m i ≠ blockLayerMod m j) :
    (blockLayerMod m i).minFac ≠ (blockLayerMod m j).minFac := by
  have hpSpec := freshPrimeAvoiding_spec #m.primeFactors m.primeFactors le_rfl
  set pStar := freshPrimeAvoiding #m.primeFactors m.primeFactors le_rfl
  have hpStar_min : pStar.minFac = pStar := hpSpec.1.minFac_eq
  unfold blockLayerMod at hne ⊢
  by_cases hi : i.1 < #m.primeFactors <;> by_cases hj : j.1 < #m.primeFactors
  · rw [dite_eq_left hi, dite_eq_left hj] at hne ⊢
    rw [minFac_modPrimePowVec hm, minFac_modPrimePowVec hm]
    intro heq
    have hsub : modPrimeEquiv m ⟨i.1, hi⟩ = modPrimeEquiv m ⟨j.1, hj⟩ := Subtype.ext heq
    have hidx : (⟨i.1, hi⟩ : Fin #m.primeFactors) = ⟨j.1, hj⟩ := (modPrimeEquiv m).injective hsub
    exact hne (congr_arg (modPrimePowVec m) hidx)
  · rw [dite_eq_left hi, dite_eq_right hj, minFac_modPrimePowVec hm, hpStar_min]
    intro heq
    exact hpSpec.2.2.1 (heq ▸ (modPrimeEquiv m ⟨i.1, hi⟩).2)
  · rw [dite_eq_right hi, dite_eq_left hj, hpStar_min, minFac_modPrimePowVec hm]
    intro heq
    exact hpSpec.2.2.1 (heq.symm ▸ (modPrimeEquiv m ⟨j.1, hj⟩).2)
  · rw [dite_eq_right hi, dite_eq_right hj] at hne
    exact absurd rfl hne

private theorem prod_fin_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∀ N : ℕ, (∏ j : Fin N, f j.1) = ∏ j ∈ range N, f j
  | 0 => by simp
  | N + 1 => by
      rw [Fin.prod_univ_castSucc, prod_range_succ, ← prod_fin_eq_prod_range f N]
      rfl

private theorem prod_blockLayerMod {m : ℕ} (hm : 2 ≤ m) :
    (∏ i : Fin (#m.primeFactors + 2), blockLayerMod m i) =
      m * (freshPrimeAvoiding #m.primeFactors m.primeFactors le_rfl) ^ 2 := by
  set r := #m.primeFactors
  set pStar := freshPrimeAvoiding r m.primeFactors le_rfl
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have hlast1 : blockLayerMod m (Fin.last (r + 1)) = pStar := by
    unfold blockLayerMod
    exact dite_eq_right (by simp [Fin.last]; omega)
  have hlast2 : blockLayerMod m (Fin.last r).castSucc = pStar := by
    unfold blockLayerMod
    exact dite_eq_right (by simp [Fin.last, r])
  have hinit : (∏ i : Fin r, blockLayerMod m i.castSucc.castSucc) = m := by
    have hcongr : ∀ i : Fin r, blockLayerMod m i.castSucc.castSucc = modPrimePowVec m i := by
      intro i
      unfold blockLayerMod
      have hi : (i.castSucc.castSucc : ℕ) < #m.primeFactors := by simp [r]
      rw [dite_eq_left hi]
      rfl
    simp_rw [hcongr]
    exact prod_modPrimePowVec hm
  rw [hinit, hlast2, hlast1]
  ring

private theorem prod_periodic_blockLayerMod {m : ℕ} (hm : 2 ≤ m) :
    ∀ d : ℕ,
      (∏ j : Fin (cc0LayeredDepth m d),
        blockLayerMod m ⟨j.1 % (#m.primeFactors + 2), Nat.mod_lt _ (by omega)⟩) =
      (m * (freshPrimeAvoiding #m.primeFactors m.primeFactors le_rfl) ^ 2) ^ d
  | 0 => by simp [cc0LayeredDepth]
  | d + 1 => by
      set B := #m.primeFactors + 2
      let f : ℕ → ℕ := fun k => blockLayerMod m ⟨k % B, Nat.mod_lt _ (by omega)⟩
      have h1 : cc0LayeredDepth m (d + 1) = cc0LayeredDepth m d + B := by
        simp only [cc0LayeredDepth, B]
        ring
      change (∏ j : Fin (cc0LayeredDepth m (d + 1)), f j.1) = _
      rw [prod_fin_eq_prod_range f (cc0LayeredDepth m (d + 1)), h1, prod_range_add]
      have hprev : (∏ k ∈ range (cc0LayeredDepth m d), f k) =
          (m * (freshPrimeAvoiding #m.primeFactors m.primeFactors le_rfl) ^ 2) ^ d := by
        rw [← prod_fin_eq_prod_range f (cc0LayeredDepth m d)]
        exact prod_periodic_blockLayerMod hm d
      have htail : (∏ k ∈ range B, f (cc0LayeredDepth m d + k)) =
          m * (freshPrimeAvoiding #m.primeFactors m.primeFactors le_rfl) ^ 2 := by
        have hfin : (∏ i : Fin (#m.primeFactors + 2), blockLayerMod m i) =
            ∏ i : Fin (#m.primeFactors + 2),
              (if hk : i.1 < B then blockLayerMod m ⟨i.1, hk⟩ else 1) :=
          Finset.prod_congr rfl fun i _ => by rw [dite_eq_left i.2]
        rw [← prod_blockLayerMod hm, hfin,
          prod_fin_eq_prod_range (fun k =>
            if hk : k < B then blockLayerMod m ⟨k, hk⟩ else 1) B]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkB : k < B := mem_range.1 hk
        rw [dite_eq_left hkB]
        dsimp only [f]
        have hmul : cc0LayeredDepth m d = B * d := rfl
        have hmod : (cc0LayeredDepth m d + k) % B = k := by
          rw [hmul, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hkB]
        exact congr_arg (blockLayerMod m) (Fin.ext hmod)
      rw [hprev, htail, ← pow_succ]

/-! ### 2. Automorphism-invariant canonical topological level on `ModularCircuit` -/

namespace ModularCircuit

variable {n : ℕ} {G : Type*} [Fintype G] [DecidableEq G] (C : ModularCircuit n G)

/-- Canonical `.modGate`-depth of node `g`: `0` on `.input` and `.andGate`, and
`1 + sup_{g' ∈ wires g} canonicalLevel g'` on `.modGate m`. Invariant under all circuit
automorphisms and bounded by `C.level g ≤ C.depth`. -/
def canonicalLevel (m : ℕ) : G → ℕ :=
  C.wf_wires.fix fun g rec =>
    if C.op g = .modGate m then
      1 + (C.wires g).attach.sup fun g' => rec g'.1 g'.2
    else
      0

theorem canonicalLevel_of_ne_modGate {m : ℕ} {g : G} (hg : C.op g ≠ .modGate m) :
    C.canonicalLevel m g = 0 := by
  rw [canonicalLevel, WellFounded.fix_eq, ite_eq_right hg]

theorem canonicalLevel_of_modGate {m : ℕ} {g : G} (hg : C.op g = .modGate m) :
    C.canonicalLevel m g = 1 + (C.wires g).sup (C.canonicalLevel m) := by
  conv_lhs => rw [canonicalLevel, WellFounded.fix_eq, ite_eq_left hg]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun u _ => Finset.le_sup (f := C.canonicalLevel m) u.2
  · exact Finset.sup_le fun v hv =>
      Finset.le_sup (f := fun u : {x // x ∈ C.wires g} => C.canonicalLevel m u.1)
        (b := ⟨v, hv⟩) (mem_attach _ ⟨v, hv⟩)

theorem pos_canonicalLevel_of_modGate {m : ℕ} {g : G} (hg : C.op g = .modGate m) :
    1 ≤ C.canonicalLevel m g := by
  rw [C.canonicalLevel_of_modGate hg]
  omega

theorem canonicalLevel_lt_of_mem_wires {m : ℕ} {g g' : G} (hg : C.op g = .modGate m)
    (hg' : g' ∈ C.wires g) :
    C.canonicalLevel m g' < C.canonicalLevel m g := by
  rw [C.canonicalLevel_of_modGate hg]
  have hle : C.canonicalLevel m g' ≤ (C.wires g).sup (C.canonicalLevel m) :=
    Finset.le_sup (f := C.canonicalLevel m) hg'
  omega

theorem canonicalLevel_le_level (m : ℕ) (g : G) : C.canonicalLevel m g ≤ C.level g := by
  induction g using C.wf_wires.induction with
  | h g ih =>
    by_cases hg : C.op g = .modGate m
    · rw [C.canonicalLevel_of_modGate hg]
      have hpos : 1 ≤ C.level g :=
        C.level_pos_of_ne_input g (by rw [hg]; exact NodeOp.noConfusion)
      by_cases hne : (C.wires g).Nonempty
      · obtain ⟨g', hg', hsup⟩ := Finset.exists_mem_eq_sup (C.wires g) hne (C.canonicalLevel m)
        have hlt : C.level g' < C.level g := C.level_lt_of_mem_wires hg'
        have hih := ih g' hg'
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sup_empty]
        simpa using hpos
    · rw [C.canonicalLevel_of_ne_modGate hg]
      exact Nat.zero_le _

theorem canonicalLevel_le_depth (m : ℕ) (g : G) : C.canonicalLevel m g ≤ C.depth :=
  (C.canonicalLevel_le_level m g).trans (C.level_le_depth g)

theorem canonicalLevel_perm {m : ℕ} {π : Equiv.Perm (Fin n)} (α : C.AutoExtends π) (g : G) :
    C.canonicalLevel m (α.perm g) = C.canonicalLevel m g := by
  induction g using C.wf_wires.induction with
  | h g ih =>
    by_cases hg : C.op g = .modGate m
    · have hpg : C.op (α.perm g) = .modGate m := (α.map_op g).trans hg
      rw [C.canonicalLevel_of_modGate hpg, C.canonicalLevel_of_modGate hg]
      congr 1
      apply le_antisymm
      · refine Finset.sup_le fun u' hu' => ?_
        have hu : α.perm.symm u' ∈ C.wires g :=
          (α.map_wires g (α.perm.symm u')).2 (by simpa using hu')
        have heq : C.canonicalLevel m u' = C.canonicalLevel m (α.perm.symm u') := by
          simpa using ih (α.perm.symm u') hu
        rw [heq]
        exact Finset.le_sup (f := C.canonicalLevel m) hu
      · refine Finset.sup_le fun u hu => ?_
        rw [← ih u hu]
        exact Finset.le_sup (f := C.canonicalLevel m) ((α.map_wires g u).1 hu)
    · have hpg : C.op (α.perm g) ≠ .modGate m := by rwa [α.map_op g]
      rw [C.canonicalLevel_of_ne_modGate hpg, C.canonicalLevel_of_ne_modGate hg]

end ModularCircuit

/-! ### 3. Lemma 3.2: symmetry-preserving conversion to `LayeredModularCircuit` -/

/-- Node carrier of the layered modular circuit constructed from a `CC^0[m]` circuit:
- `.input i`: input `x_i` at layer `0`,
- `.inputCopy i`: fan-in-`1` bottom `AND` copy of `x_i` at layer `1`,
- `.andGate a`: bottom `AND` gate `a` at layer `1`,
- `.modResidue u t`: `MOD_{q_t}` gate for `.modGate m` node `u` and `t : Fin r`,
- `.modNeg u t`: `MOD_{p_*}` negation gate for `(u, t)`,
- `.modOut u`: `MOD_{p_*}` De Morgan conjunction output gate for `u`. -/
inductive CC0LayeredNode (n r : ℕ) (A M : Type*) : Type _ where
  | input (i : Fin n) : CC0LayeredNode n r A M
  | inputCopy (i : Fin n) : CC0LayeredNode n r A M
  | andGate (a : A) : CC0LayeredNode n r A M
  | modResidue (u : M) (t : Fin r) : CC0LayeredNode n r A M
  | modNeg (u : M) (t : Fin r) : CC0LayeredNode n r A M
  | modOut (u : M) : CC0LayeredNode n r A M
  deriving DecidableEq

/-- Canonical sum equivalence equipping `CC0LayeredNode` with `Fintype` and exact size accounting.
-/
def cc0LayeredNodeEquiv (n r : ℕ) (A M : Type*) :
    CC0LayeredNode n r A M ≃ Fin n ⊕ Fin n ⊕ A ⊕ (M × Fin r) ⊕ (M × Fin r) ⊕ M where
  toFun
    | .input i => .inl i
    | .inputCopy i => .inr (.inl i)
    | .andGate a => .inr (.inr (.inl a))
    | .modResidue u t => .inr (.inr (.inr (.inl (u, t))))
    | .modNeg u t => .inr (.inr (.inr (.inr (.inl (u, t)))))
    | .modOut u => .inr (.inr (.inr (.inr (.inr u))))
  invFun
    | .inl i => .input i
    | .inr (.inl i) => .inputCopy i
    | .inr (.inr (.inl a)) => .andGate a
    | .inr (.inr (.inr (.inl (u, t)))) => .modResidue u t
    | .inr (.inr (.inr (.inr (.inl (u, t))))) => .modNeg u t
    | .inr (.inr (.inr (.inr (.inr u)))) => .modOut u
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with i | i | a | ⟨u, t⟩ | ⟨u, t⟩ | u <;> rfl

instance instFintypeCC0LayeredNode (n r : ℕ) (A M : Type*) [Fintype A] [Fintype M] :
    Fintype (CC0LayeredNode n r A M) :=
  Fintype.ofEquiv _ (cc0LayeredNodeEquiv n r A M).symm

/-- Embedding of input indices `Fin n` into `CC0LayeredNode`. -/
def CC0LayeredNode.inputEmb {n r : ℕ} {A M : Type*} : Fin n ↪ CC0LayeredNode n r A M :=
  ⟨CC0LayeredNode.input, fun {_ _} h => by cases h; rfl⟩

/-- Embedding of residue indices `Fin r` into `.modNeg u` gates of `CC0LayeredNode`. -/
def CC0LayeredNode.modNegEmb {n r : ℕ} {A M : Type*} (u : M) : Fin r ↪ CC0LayeredNode n r A M :=
  ⟨CC0LayeredNode.modNeg u, fun {_ _} h => by cases h; rfl⟩

section CC0Conversion

universe u
variable {n m d₀ : ℕ} {G : Type u} [Fintype G] [DecidableEq G]

/-- Subtype of bottom `.andGate` nodes of `C`. -/
abbrev AndSub (C : ModularCircuit n G) := {g : G // C.op g = .andGate}

/-- Subtype of `.modGate m` nodes of `C`. -/
abbrev ModSub (C : ModularCircuit n G) (m : ℕ) := {g : G // C.op g = .modGate m}

/-- Node carrier of `cc0ToLayered C`. -/
abbrev LayeredCarrier (C : ModularCircuit n G) (m : ℕ) :=
  CC0LayeredNode n #m.primeFactors (AndSub C) (ModSub C m)

private noncomputable def nodeRep (C : ModularCircuit n G) (_hm : 2 ≤ m)
    (hC : C.IsModAndCircuit m d₀) (g : G) : LayeredCarrier C m :=
  if hin : C.op g = .input then
    .inputCopy (Classical.choose (C.inputs_of_op g hin))
  else if hand : C.op g = .andGate then
    .andGate ⟨g, hand⟩
  else
    have hmod : C.op g = .modGate m := by
      rcases hC g with h1 | h2 | ⟨h3, _, _⟩
      · exact absurd h1 hin
      · exact h2
      · exact absurd h3 hand
    .modOut ⟨g, hmod⟩

private theorem nodeRep_inputs (C : ModularCircuit n G) (hm : 2 ≤ m)
    (hC : C.IsModAndCircuit m d₀) (i : Fin n) :
    nodeRep C hm hC (C.inputs i) = .inputCopy i := by
  unfold nodeRep
  rw [dite_eq_left (C.op_inputs i)]
  congr 1
  exact C.inputs.injective (Classical.choose_spec (C.inputs_of_op (C.inputs i) (C.op_inputs i)))

private theorem nodeRep_andGate (C : ModularCircuit n G) (hm : 2 ≤ m)
    (hC : C.IsModAndCircuit m d₀) {g : G} (hg : C.op g = .andGate) :
    nodeRep C hm hC g = .andGate ⟨g, hg⟩ := by
  unfold nodeRep
  have hne : C.op g ≠ .input := by rw [hg]; exact NodeOp.noConfusion
  rw [dite_eq_right hne, dite_eq_left hg]

private theorem nodeRep_modGate (C : ModularCircuit n G) (hm : 2 ≤ m)
    (hC : C.IsModAndCircuit m d₀) {g : G} (hg : C.op g = .modGate m) :
    nodeRep C hm hC g = .modOut ⟨g, hg⟩ := by
  unfold nodeRep
  have hne1 : C.op g ≠ .input := by rw [hg]; exact NodeOp.noConfusion
  have hne2 : C.op g ≠ .andGate := by rw [hg]; exact NodeOp.noConfusion
  rw [dite_eq_right hne1, dite_eq_right hne2]

private theorem injective_nodeRep (C : ModularCircuit n G) (hm : 2 ≤ m)
    (hC : C.IsModAndCircuit m d₀) :
    Function.Injective (nodeRep C hm hC) := by
  intro g₁ g₂ heq
  rcases hC g₁ with h1 | h1 | ⟨h1, _, _⟩ <;> rcases hC g₂ with h2 | h2 | ⟨h2, _, _⟩
  · obtain ⟨i₁, rfl⟩ := C.inputs_of_op g₁ h1
    obtain ⟨i₂, rfl⟩ := C.inputs_of_op g₂ h2
    rw [nodeRep_inputs, nodeRep_inputs] at heq
    cases heq
    rfl
  · obtain ⟨i₁, rfl⟩ := C.inputs_of_op g₁ h1
    rw [nodeRep_inputs, nodeRep_modGate C hm hC h2] at heq
    cases heq
  · obtain ⟨i₁, rfl⟩ := C.inputs_of_op g₁ h1
    rw [nodeRep_inputs, nodeRep_andGate C hm hC h2] at heq
    cases heq
  · obtain ⟨i₂, rfl⟩ := C.inputs_of_op g₂ h2
    rw [nodeRep_modGate C hm hC h1, nodeRep_inputs] at heq
    cases heq
  · rw [nodeRep_modGate C hm hC h1, nodeRep_modGate C hm hC h2] at heq
    cases heq
    rfl
  · rw [nodeRep_modGate C hm hC h1, nodeRep_andGate C hm hC h2] at heq
    cases heq
  · obtain ⟨i₂, rfl⟩ := C.inputs_of_op g₂ h2
    rw [nodeRep_andGate C hm hC h1, nodeRep_inputs] at heq
    cases heq
  · rw [nodeRep_andGate C hm hC h1, nodeRep_modGate C hm hC h2] at heq
    cases heq
  · rw [nodeRep_andGate C hm hC h1, nodeRep_andGate C hm hC h2] at heq
    cases heq
    rfl

private noncomputable def nodeRepEmb (C : ModularCircuit n G) (hm : 2 ≤ m)
    (hC : C.IsModAndCircuit m d₀) : G ↪ LayeredCarrier C m :=
  ⟨nodeRep C hm hC, fun {_ _} h => injective_nodeRep C hm hC h⟩

private def cc0LayeredLayer (C : ModularCircuit n G) (m : ℕ) : LayeredCarrier C m → ℕ
  | .input _ => 0
  | .inputCopy _ => 1
  | .andGate _ => 1
  | .modResidue u t => (#m.primeFactors + 2) * (C.canonicalLevel m u.1 - 1) + t.1 + 2
  | .modNeg u _ => (#m.primeFactors + 2) * (C.canonicalLevel m u.1 - 1) + #m.primeFactors + 2
  | .modOut u => (#m.primeFactors + 2) * (C.canonicalLevel m u.1 - 1) + #m.primeFactors + 3

private noncomputable def cc0LayeredWires (C : ModularCircuit n G) (hm : 2 ≤ m)
    (hC : C.IsModAndCircuit m d₀) : LayeredCarrier C m → Finset (LayeredCarrier C m)
  | .input _ => ∅
  | .inputCopy i => {.input i}
  | .andGate a =>
      (univ.filter fun i : Fin n => C.inputs i ∈ C.wires a.1).map CC0LayeredNode.inputEmb
  | .modResidue u _ =>
      (C.wires u.1).map (nodeRepEmb C hm hC)
  | .modNeg u t => {.modResidue u t}
  | .modOut u =>
      (univ : Finset (Fin #m.primeFactors)).map (CC0LayeredNode.modNegEmb u)

/-- Canonical `LayeredModularCircuit` equivalent to a `CC^0[m]` circuit `C` (**Lemma 3.2**). -/
noncomputable def cc0ToLayered (C : ModularCircuit n G) (hm : 2 ≤ m)
    (hC : C.IsModAndCircuit m d₀) :
    LayeredModularCircuit n (cc0LayeredDepth m C.depth) (LayeredCarrier C m) where
  inputs := CC0LayeredNode.inputEmb
  output := nodeRep C hm hC C.output
  bottomFanIn := max 1 d₀
  layerMod j := blockLayerMod m ⟨j.1 % (#m.primeFactors + 2), Nat.mod_lt _ (by omega)⟩
  layer := cc0LayeredLayer C m
  wires := cc0LayeredWires C hm hC
  primePow_layerMod j := isPrimePow_blockLayerMod hm _
  distinct_primes i j hne := distinct_primes_blockLayerMod hm _ _ hne
  layer_eq_zero_iff x := by
    cases x with
    | input i => exact ⟨fun _ => ⟨i, rfl⟩, fun _ => rfl⟩
    | inputCopy _ => exact ⟨fun h => by simp [cc0LayeredLayer] at h, fun ⟨_, h⟩ => by cases h⟩
    | andGate _ => exact ⟨fun h => by simp [cc0LayeredLayer] at h, fun ⟨_, h⟩ => by cases h⟩
    | modResidue _ _ => exact ⟨fun h => by simp [cc0LayeredLayer] at h, fun ⟨_, h⟩ => by cases h⟩
    | modNeg _ _ => exact ⟨fun h => by simp [cc0LayeredLayer] at h, fun ⟨_, h⟩ => by cases h⟩
    | modOut _ => exact ⟨fun h => by simp [cc0LayeredLayer] at h, fun ⟨_, h⟩ => by cases h⟩
  layer_le x := by
    cases x with
    | input _ => simp [cc0LayeredLayer]
    | inputCopy _ => simp [cc0LayeredLayer]
    | andGate _ => simp [cc0LayeredLayer]
    | modResidue u t =>
      dsimp only [cc0LayeredLayer, cc0LayeredDepth]
      have hpos := C.pos_canonicalLevel_of_modGate u.2
      have hle := C.canonicalLevel_le_depth m u.1
      have hmul : (#m.primeFactors + 2) * (C.canonicalLevel m u.1 - 1 + 1) ≤
          (#m.primeFactors + 2) * C.depth :=
        Nat.mul_le_mul_left _ (by omega)
      have hexp : (#m.primeFactors + 2) * (C.canonicalLevel m u.1 - 1 + 1) =
          (#m.primeFactors + 2) * (C.canonicalLevel m u.1 - 1) + (#m.primeFactors + 2) := by ring
      have ht := t.2
      omega
    | modNeg u _ =>
      dsimp only [cc0LayeredLayer, cc0LayeredDepth]
      have hpos := C.pos_canonicalLevel_of_modGate u.2
      have hle := C.canonicalLevel_le_depth m u.1
      have hmul : (#m.primeFactors + 2) * (C.canonicalLevel m u.1 - 1 + 1) ≤
          (#m.primeFactors + 2) * C.depth :=
        Nat.mul_le_mul_left _ (by omega)
      have hexp : (#m.primeFactors + 2) * (C.canonicalLevel m u.1 - 1 + 1) =
          (#m.primeFactors + 2) * (C.canonicalLevel m u.1 - 1) + (#m.primeFactors + 2) := by ring
      omega
    | modOut u =>
      dsimp only [cc0LayeredLayer, cc0LayeredDepth]
      have hpos := C.pos_canonicalLevel_of_modGate u.2
      have hle := C.canonicalLevel_le_depth m u.1
      have hmul : (#m.primeFactors + 2) * (C.canonicalLevel m u.1 - 1 + 1) ≤
          (#m.primeFactors + 2) * C.depth :=
        Nat.mul_le_mul_left _ (by omega)
      have hexp : (#m.primeFactors + 2) * (C.canonicalLevel m u.1 - 1 + 1) =
          (#m.primeFactors + 2) * (C.canonicalLevel m u.1 - 1) + (#m.primeFactors + 2) := by ring
      omega
  wires_of_layer_zero x hx := by
    cases x <;> simp [cc0LayeredLayer, cc0LayeredWires] at hx ⊢
  wires_of_layer_one x hx := by
    cases x with
    | input _ => simp [cc0LayeredLayer] at hx
    | inputCopy i =>
      refine ⟨by simp [cc0LayeredWires], fun g' hg' => ?_⟩
      simp only [cc0LayeredWires, mem_singleton] at hg'
      subst hg'
      rfl
    | andGate a =>
      have hand_spec : #(C.wires a.1) ≤ d₀ ∧ ∀ g' ∈ C.wires a.1, C.op g' = .input := by
        rcases hC a.1 with h1 | h2 | ⟨_, hcard, hws⟩
        · exact absurd (a.2.symm.trans h1) NodeOp.noConfusion
        · exact absurd (a.2.symm.trans h2) NodeOp.noConfusion
        · exact ⟨hcard, hws⟩
      refine ⟨?_, fun g' hg' => ?_⟩
      · simp only [cc0LayeredWires, card_map]
        have hcard : #(univ.filter fun i : Fin n => C.inputs i ∈ C.wires a.1) ≤ #(C.wires a.1) :=
          Finset.card_le_card_of_injOn C.inputs (fun _ hi => (mem_filter.1 hi).2)
            (fun _ _ _ _ hij => C.inputs.injective hij)
        exact hcard.trans (hand_spec.1.trans (le_max_right 1 d₀))
      · simp only [cc0LayeredWires, mem_map] at hg'
        obtain ⟨i, _, rfl⟩ := hg'
        rfl
    | modResidue _ _ => simp [cc0LayeredLayer] at hx
    | modNeg _ _ => simp [cc0LayeredLayer] at hx
    | modOut _ => simp [cc0LayeredLayer] at hx
  wires_of_layer_ge_two x hx g' hg' := by
    cases x with
    | input _ => simp [cc0LayeredLayer] at hx
    | inputCopy _ => simp [cc0LayeredLayer] at hx
    | andGate _ => simp [cc0LayeredLayer] at hx
    | modResidue u t =>
      simp only [cc0LayeredWires, mem_map] at hg'
      obtain ⟨w, hw, rfl⟩ := hg'
      change 1 ≤ cc0LayeredLayer C m (nodeRep C hm hC w) ∧
        cc0LayeredLayer C m (nodeRep C hm hC w) < cc0LayeredLayer C m (.modResidue u t)
      rcases hC w with hwin | hwmod | ⟨hwand, _, _⟩
      · obtain ⟨i, rfl⟩ := C.inputs_of_op w hwin
        rw [nodeRep_inputs]
        simp only [cc0LayeredLayer]
        omega
      · rw [nodeRep_modGate C hm hC hwmod]
        dsimp only [cc0LayeredLayer]
        have hpos_w := C.pos_canonicalLevel_of_modGate hwmod
        have hlt_wu := C.canonicalLevel_lt_of_mem_wires u.2 hw
        have hmul : (#m.primeFactors + 2) * (C.canonicalLevel m w - 1 + 1) ≤
            (#m.primeFactors + 2) * (C.canonicalLevel m u.1 - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hexp : (#m.primeFactors + 2) * (C.canonicalLevel m w - 1 + 1) =
            (#m.primeFactors + 2) * (C.canonicalLevel m w - 1) + (#m.primeFactors + 2) := by ring
        omega
      · rw [nodeRep_andGate C hm hC hwand]
        simp only [cc0LayeredLayer]
        omega
    | modNeg u t =>
      simp only [cc0LayeredWires, mem_singleton] at hg'
      subst hg'
      dsimp only [cc0LayeredLayer]
      have ht := t.2
      omega
    | modOut u =>
      simp only [cc0LayeredWires, mem_map] at hg'
      obtain ⟨t, _, rfl⟩ := hg'
      change 1 ≤ cc0LayeredLayer C m (.modNeg u t) ∧
        cc0LayeredLayer C m (.modNeg u t) < cc0LayeredLayer C m (.modOut u)
      dsimp only [cc0LayeredLayer]
      omega

private theorem size_cc0ToLayered_le (C : ModularCircuit n G) (hm : 2 ≤ m)
    (hC : C.IsModAndCircuit m d₀) :
    (cc0ToLayered C hm hC).size ≤ cc0LayeredSizeBound m C.size := by
  set r := #m.primeFactors
  have hcard : (cc0ToLayered C hm hC).size =
      n + n + Fintype.card (AndSub C) + r * Fintype.card (ModSub C m) +
        r * Fintype.card (ModSub C m) + Fintype.card (ModSub C m) := by
    change Fintype.card (LayeredCarrier C m) = _
    rw [Fintype.card_congr (cc0LayeredNodeEquiv n r (AndSub C) (ModSub C m))]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  have hpart : n + Fintype.card (AndSub C) + Fintype.card (ModSub C m) ≤ C.size := by
    let emb : Fin n ⊕ AndSub C ⊕ ModSub C m ↪ G :=
      { toFun := fun s => match s with
          | .inl i => C.inputs i
          | .inr (.inl a) => a.1
          | .inr (.inr u) => u.1
        inj' := fun s₁ s₂ h => by
          rcases s₁ with i₁ | a₁ | u₁ <;> rcases s₂ with i₂ | a₂ | u₂ <;> dsimp only at h
          · exact congr_arg Sum.inl (C.inputs.injective h)
          · exfalso
            have := C.op_inputs i₁
            rw [h, a₂.2] at this
            exact NodeOp.noConfusion this
          · exfalso
            have := C.op_inputs i₁
            rw [h, u₂.2] at this
            exact NodeOp.noConfusion this
          · exfalso
            have := C.op_inputs i₂
            rw [← h, a₁.2] at this
            exact NodeOp.noConfusion this
          · exact congr_arg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
          · exfalso
            have := a₁.2
            rw [h, u₂.2] at this
            exact NodeOp.noConfusion this
          · exfalso
            have := C.op_inputs i₂
            rw [← h, u₁.2] at this
            exact NodeOp.noConfusion this
          · exfalso
            have := u₁.2
            rw [h, a₂.2] at this
            exact NodeOp.noConfusion this
          · exact congr_arg (Sum.inr ∘ Sum.inr) (Subtype.ext h) }
    have hle := (Fintype.card_le_of_injective emb emb.injective).trans_eq C.card_carrier_eq_size
    simpa only [Fintype.card_sum, Fintype.card_fin, add_assoc] using hle
  have hn_le : n ≤ C.size := C.inputs_le_size
  rw [hcard]
  unfold cc0LayeredSizeBound
  change n + n + Fintype.card (AndSub C) + r * Fintype.card (ModSub C m) +
      r * Fintype.card (ModSub C m) + Fintype.card (ModSub C m) ≤ (2 * r + 2) * C.size
  nlinarith

private theorem prod_layerMod_cc0ToLayered_le (C : ModularCircuit n G) (hm : 2 ≤ m)
    (hC : C.IsModAndCircuit m d₀) :
    (∏ j : Fin (cc0LayeredDepth m C.depth), (cc0ToLayered C hm hC).layerMod j) ≤
      (cc0ModFactor m) ^ C.depth := by
  change (∏ j : Fin (cc0LayeredDepth m C.depth),
      blockLayerMod m ⟨j.1 % (#m.primeFactors + 2), Nat.mod_lt _ (by omega)⟩) ≤ _
  rw [prod_periodic_blockLayerMod hm C.depth]
  refine Nat.pow_le_pow_left ?_ C.depth
  have hpSpec := freshPrimeAvoiding_spec #m.primeFactors m.primeFactors le_rfl
  exact Nat.mul_le_mul_left m (Nat.pow_le_pow_left hpSpec.2.2.2 2)

private theorem evalNode_nodeRep (C : ModularCircuit n G) (hm : 2 ≤ m)
    (hC : C.IsModAndCircuit m d₀) (x : Cslib.BitString n) (g : G) :
    (cc0ToLayered C hm hC).evalNode x (nodeRep C hm hC g) = C.evalNode x g := by
  let L := cc0ToLayered C hm hC
  change L.evalNode x (nodeRep C hm hC g) = C.evalNode x g
  induction g using C.wf_wires.induction with
  | h g ih =>
    rcases hC g with hin | hmod | ⟨hand, _, hws⟩
    · obtain ⟨i, rfl⟩ := C.inputs_of_op g hin
      rw [nodeRep_inputs, C.evalNode_input]
      have hl1 : L.layer (.inputCopy i) = 1 := rfl
      rw [L.evalNode_layer_one x hl1]
      have hw : L.wires (.inputCopy i) = {.input i} := rfl
      rw [hw]
      have hinp : L.evalNode x (.input i) = x i := L.evalNode_input x i
      simp [hinp]
    · rw [nodeRep_modGate C hm hC hmod, C.evalNode_modGate x hmod]
      let u : ModSub C m := ⟨g, hmod⟩
      set r := #m.primeFactors
      set B := r + 2
      set k := C.canonicalLevel m g - 1
      set pStar := freshPrimeAvoiding r m.primeFactors le_rfl
      have hpSpec := freshPrimeAvoiding_spec r m.primeFactors le_rfl
      -- Step 1: evaluate `.modResidue u t` for each `t : Fin r`.
      have heval_res (t : Fin r) :
          L.evalNode x (.modResidue u t) =
            decide (#((C.wires g).filter fun g' => C.evalNode x g' = true) %
              modPrimePowVec m t = 0) := by
        have hl_ge : 2 ≤ L.layer (.modResidue u t) := by
          change 2 ≤ B * k + t.1 + 2; omega
        rw [L.evalNode_layer_ge_two x hl_ge]
        have hmod_idx : L.layerMod ⟨L.layer (.modResidue u t) - 2,
            by have := L.layer_le (.modResidue u t); omega⟩ = modPrimePowVec m t := by
          change blockLayerMod m ⟨(B * k + t.1 + 2 - 2) % B, _⟩ = _
          have hrem : (B * k + t.1 + 2 - 2) % B = t.1 := by
            rw [Nat.add_sub_cancel, Nat.mul_add_mod_self_left,
              Nat.mod_eq_of_lt (by omega : t.1 < B)]
          unfold blockLayerMod
          have ht_lt : (B * k + t.1 + 2 - 2) % B < #m.primeFactors := by
            rw [hrem]
            exact t.2
          rw [dite_eq_left ht_lt]
          exact congr_arg (modPrimePowVec m) (Fin.ext hrem)
        rw [hmod_idx]
        have hcard_eq : #((L.wires (.modResidue u t)).filter fun y => L.evalNode x y = true) =
            #((C.wires g).filter fun g' => C.evalNode x g' = true) := by
          change #(((C.wires g).map (nodeRepEmb C hm hC)).filter
              fun y => L.evalNode x y = true) = _
          refine Finset.card_bij
            (fun y hy => Classical.choose (mem_map.1 (mem_filter.1 hy).1))
            (fun y hy => ?_)
            (fun y₁ hy₁ y₂ hy₂ heq => ?_)
            (fun g' hg' => ?_)
          · have hspec := Classical.choose_spec (mem_map.1 (mem_filter.1 hy).1)
            refine mem_filter.2 ⟨hspec.1, ?_⟩
            have hy_eval : L.evalNode x y = true := (mem_filter.1 hy).2
            have hrep_eq : nodeRep C hm hC (Classical.choose (mem_map.1 (mem_filter.1 hy).1)) = y :=
              hspec.2
            rw [← hrep_eq, ih _ hspec.1] at hy_eval
            exact hy_eval
          · have hs1 : nodeRep C hm hC (Classical.choose (mem_map.1 (mem_filter.1 hy₁).1)) = y₁ :=
              (Classical.choose_spec (mem_map.1 (mem_filter.1 hy₁).1)).2
            have hs2 : nodeRep C hm hC (Classical.choose (mem_map.1 (mem_filter.1 hy₂).1)) = y₂ :=
              (Classical.choose_spec (mem_map.1 (mem_filter.1 hy₂).1)).2
            exact hs1.symm.trans ((congr_arg (nodeRep C hm hC) heq).trans hs2)
          · obtain ⟨hg'w, hg't⟩ := mem_filter.1 hg'
            have hmem : nodeRep C hm hC g' ∈
                ((C.wires g).map (nodeRepEmb C hm hC)).filter
                  (fun y => L.evalNode x y = true) :=
              mem_filter.2 ⟨mem_map.2 ⟨g', hg'w, rfl⟩, by rw [ih g' hg'w]; exact hg't⟩
            refine ⟨nodeRep C hm hC g', hmem, ?_⟩
            exact injective_nodeRep C hm hC
              (Classical.choose_spec (mem_map.1 (mem_filter.1 hmem).1)).2
        rw [hcard_eq]
      -- Step 2: evaluate `.modNeg u t` (`= !evalNode (.modResidue u t)`).
      have heval_neg (t : Fin r) :
          L.evalNode x (.modNeg u t) = !(L.evalNode x (.modResidue u t)) := by
        have hl_ge : 2 ≤ L.layer (.modNeg u t) := by
          change 2 ≤ B * k + r + 2; omega
        rw [L.evalNode_layer_ge_two x hl_ge]
        have hmod_idx : L.layerMod ⟨L.layer (.modNeg u t) - 2,
            by have := L.layer_le (.modNeg u t); omega⟩ = pStar := by
          change blockLayerMod m ⟨(B * k + r + 2 - 2) % B, _⟩ = _
          have hrem : (B * k + r + 2 - 2) % B = r := by
            rw [Nat.add_sub_cancel, Nat.mul_add_mod_self_left,
              Nat.mod_eq_of_lt (by omega : r < B)]
          unfold blockLayerMod
          have hnot : ¬ (B * k + r + 2 - 2) % B < #m.primeFactors := by
            rw [hrem]
            exact Nat.lt_irrefl r
          rw [dite_eq_right hnot]
        rw [hmod_idx]
        have hw_neg : L.wires (.modNeg u t) = {.modResidue u t} := rfl
        rw [hw_neg, Finset.filter_singleton]
        have hp2 : 2 ≤ pStar := hpSpec.1.two_le
        cases hb : L.evalNode x (.modResidue u t)
        · simp
        · have h1mod : 1 % pStar ≠ 0 := by
            rw [Nat.mod_eq_of_lt (by omega : 1 < pStar)]
            omega
          simp [h1mod]
      -- Step 3: evaluate `.modOut u` and combine via `dvd_iff_forall_modPrimePowVec_dvd`.
      have hl_out : 2 ≤ L.layer (.modOut u) := by
        change 2 ≤ B * k + r + 3; omega
      rw [L.evalNode_layer_ge_two x hl_out]
      have hmod_out : L.layerMod ⟨L.layer (.modOut u) - 2,
          by have := L.layer_le (.modOut u); omega⟩ = pStar := by
        change blockLayerMod m ⟨(B * k + r + 3 - 2) % B, _⟩ = _
        have hrem : (B * k + r + 3 - 2) % B = r + 1 := by
          rw [show B * k + r + 3 - 2 = B * k + (r + 1) by omega,
            Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : r + 1 < B)]
        unfold blockLayerMod
        have hnot : ¬ (B * k + r + 3 - 2) % B < #m.primeFactors := by
          rw [hrem]
          change ¬ r + 1 < r
          omega
        rw [dite_eq_right hnot]
      rw [hmod_out]
      have hcnt : #((L.wires (.modOut u)).filter fun y => L.evalNode x y = true) =
          #(univ.filter fun t : Fin r => L.evalNode x (.modResidue u t) = false) := by
        change #(((univ : Finset (Fin r)).map (CC0LayeredNode.modNegEmb u)).filter
            fun y => L.evalNode x y = true) = _
        rw [filter_map, card_map]
        congr 1
        ext t
        simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
        change L.evalNode x (.modNeg u t) = true ↔ L.evalNode x (.modResidue u t) = false
        rw [heval_neg t, Bool.not_eq_true']
      rw [hcnt, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      set wt := #((C.wires g).filter fun g' => C.evalNode x g' = true)
      have hlt_pStar : #(univ.filter fun t : Fin r => L.evalNode x (.modResidue u t) = false) <
          pStar := by
        calc #(univ.filter fun t : Fin r => L.evalNode x (.modResidue u t) = false)
            ≤ #(univ : Finset (Fin r)) := card_filter_le _ _
          _ = r := by simp
          _ < pStar := hpSpec.2.1
      rw [Nat.mod_eq_of_lt hlt_pStar, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      simp only [mem_univ, forall_true_left, Bool.not_eq_false, heval_res, decide_eq_true_eq,
        ← Nat.dvd_iff_mod_eq_zero]
      exact (dvd_iff_forall_modPrimePowVec_dvd hm wt).symm
    · rw [nodeRep_andGate C hm hC hand, C.evalNode_andGate x hand]
      let a : AndSub C := ⟨g, hand⟩
      have hl1 : L.layer (.andGate a) = 1 := rfl
      have hinp (j : Fin n) : L.evalNode x (.input j) = x j := L.evalNode_input x j
      rw [L.evalNode_layer_one x hl1, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      change (∀ y ∈ (univ.filter fun i : Fin n => C.inputs i ∈ C.wires g).map
          CC0LayeredNode.inputEmb, L.evalNode x y = true) ↔
        (∀ g' ∈ C.wires g, C.evalNode x g' = true)
      simp only [mem_map, mem_filter, mem_univ, true_and]
      refine ⟨fun hall g' hg' => ?_, fun hall y ⟨i, hiw, hy⟩ => ?_⟩
      · obtain ⟨i, rfl⟩ := C.inputs_of_op g' (hws g' hg')
        rw [C.evalNode_input]
        have := hall (.input i) ⟨i, hg', rfl⟩
        rwa [hinp i] at this
      · subst hy
        change L.evalNode x (.input i) = true
        rw [hinp i, ← C.evalNode_input x i]
        exact hall (C.inputs i) hiw

private noncomputable def liftAutoToLayered (C : ModularCircuit n G) (hm : 2 ≤ m)
    (hC : C.IsModAndCircuit m d₀) {π : Equiv.Perm (Fin n)} (α : C.AutoExtends π) :
    LayeredCircuitIso π (cc0ToLayered C hm hC) (cc0ToLayered C hm hC) := by
  let L := cc0ToLayered C hm hC
  let permAnd : Equiv.Perm (AndSub C) :=
    { toFun := fun a => ⟨α.perm a.1, (α.map_op a.1).trans a.2⟩
      invFun := fun a => ⟨α.perm.symm a.1, by
        have h := α.map_op (α.perm.symm a.1)
        rw [α.perm.apply_symm_apply] at h
        exact h.symm.trans a.2⟩
      left_inv := fun a => Subtype.ext (α.perm.symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext (α.perm.apply_symm_apply a.1) }
  let permMod : Equiv.Perm (ModSub C m) :=
    { toFun := fun u => ⟨α.perm u.1, (α.map_op u.1).trans u.2⟩
      invFun := fun u => ⟨α.perm.symm u.1, by
        have h := α.map_op (α.perm.symm u.1)
        rw [α.perm.apply_symm_apply] at h
        exact h.symm.trans u.2⟩
      left_inv := fun u => Subtype.ext (α.perm.symm_apply_apply u.1)
      right_inv := fun u => Subtype.ext (α.perm.apply_symm_apply u.1) }
  let toF : LayeredCarrier C m → LayeredCarrier C m
    | .input i => .input (π i)
    | .inputCopy i => .inputCopy (π i)
    | .andGate a => .andGate (permAnd a)
    | .modResidue u t => .modResidue (permMod u) t
    | .modNeg u t => .modNeg (permMod u) t
    | .modOut u => .modOut (permMod u)
  let invF : LayeredCarrier C m → LayeredCarrier C m
    | .input i => .input (π.symm i)
    | .inputCopy i => .inputCopy (π.symm i)
    | .andGate a => .andGate (permAnd.symm a)
    | .modResidue u t => .modResidue (permMod.symm u) t
    | .modNeg u t => .modNeg (permMod.symm u) t
    | .modOut u => .modOut (permMod.symm u)
  let eqv : Equiv.Perm (LayeredCarrier C m) :=
    { toFun := toF
      invFun := invF
      left_inv := fun x => by cases x <;> simp [toF, invF]
      right_inv := fun x => by cases x <;> simp [toF, invF] }
  have hrep (g : G) : eqv (nodeRep C hm hC g) = nodeRep C hm hC (α.perm g) := by
    rcases hC g with hin | hmod | ⟨hand, _, _⟩
    · obtain ⟨i, rfl⟩ := C.inputs_of_op g hin
      rw [nodeRep_inputs, α.map_inputs, nodeRep_inputs]
      rfl
    · have hpm : C.op (α.perm g) = .modGate m := (α.map_op g).trans hmod
      rw [nodeRep_modGate C hm hC hmod, nodeRep_modGate C hm hC hpm]
      rfl
    · have hpa : C.op (α.perm g) = .andGate := (α.map_op g).trans hand
      rw [nodeRep_andGate C hm hC hand, nodeRep_andGate C hm hC hpa]
      rfl
  refine
    { equiv := eqv
      layerMod_eq := rfl
      map_inputs := fun i => rfl
      map_output := by
        change eqv (nodeRep C hm hC C.output) = nodeRep C hm hC C.output
        rw [hrep C.output, α.map_output]
      map_layer := fun x => by
        cases x with
        | input _ => rfl
        | inputCopy _ => rfl
        | andGate _ => rfl
        | modResidue u t =>
          change cc0LayeredLayer C m (.modResidue (permMod u) t) =
            cc0LayeredLayer C m (.modResidue u t)
          have hperm : (permMod u).1 = α.perm u.1 := rfl
          dsimp only [cc0LayeredLayer]
          rw [hperm, C.canonicalLevel_perm α u.1]
        | modNeg u t =>
          change cc0LayeredLayer C m (.modNeg (permMod u) t) =
            cc0LayeredLayer C m (.modNeg u t)
          have hperm : (permMod u).1 = α.perm u.1 := rfl
          dsimp only [cc0LayeredLayer]
          rw [hperm, C.canonicalLevel_perm α u.1]
        | modOut u =>
          change cc0LayeredLayer C m (.modOut (permMod u)) =
            cc0LayeredLayer C m (.modOut u)
          have hperm : (permMod u).1 = α.perm u.1 := rfl
          dsimp only [cc0LayeredLayer]
          rw [hperm, C.canonicalLevel_perm α u.1]
      map_wires := fun x y => by
        cases x with
        | input _ =>
          change y ∈ (∅ : Finset _) ↔ eqv y ∈ (∅ : Finset _)
          simp
        | inputCopy i =>
          change y ∈ ({.input i} : Finset _) ↔ eqv y ∈ ({.input (π i)} : Finset _)
          cases y <;> simp [eqv, toF]
        | andGate a =>
          change y ∈ cc0LayeredWires C hm hC (.andGate a) ↔
            eqv y ∈ cc0LayeredWires C hm hC (.andGate (permAnd a))
          cases y with
          | input j =>
            simp only [cc0LayeredWires, mem_map, mem_filter, mem_univ, true_and, eqv, toF, permAnd]
            refine ⟨fun ⟨j', hj', hjj⟩ => ?_, fun ⟨j', hj', hjj⟩ => ?_⟩
            · cases hjj
              refine ⟨π j, ?_, rfl⟩
              rw [← α.map_inputs j]
              exact (α.map_wires a.1 (C.inputs j)).1 hj'
            · cases hjj
              exact ⟨j, (α.map_wires a.1 (C.inputs j)).2 (by rwa [α.map_inputs j]), rfl⟩
          | inputCopy _ =>
            simp only [cc0LayeredWires, mem_map, mem_filter, mem_univ, true_and, eqv, toF]
            exact ⟨fun ⟨_, _, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
          | andGate _ =>
            simp only [cc0LayeredWires, mem_map, mem_filter, mem_univ, true_and, eqv, toF]
            exact ⟨fun ⟨_, _, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
          | modResidue _ _ =>
            simp only [cc0LayeredWires, mem_map, mem_filter, mem_univ, true_and, eqv, toF]
            exact ⟨fun ⟨_, _, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
          | modNeg _ _ =>
            simp only [cc0LayeredWires, mem_map, mem_filter, mem_univ, true_and, eqv, toF]
            exact ⟨fun ⟨_, _, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
          | modOut _ =>
            simp only [cc0LayeredWires, mem_map, mem_filter, mem_univ, true_and, eqv, toF]
            exact ⟨fun ⟨_, _, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
        | modResidue u t =>
          change y ∈ (C.wires u.1).map (nodeRepEmb C hm hC) ↔
            eqv y ∈ (C.wires (α.perm u.1)).map (nodeRepEmb C hm hC)
          simp only [mem_map]
          refine ⟨fun ⟨w, hw, hwy⟩ => ?_, fun ⟨w', hw', hw'y⟩ => ?_⟩
          · subst hwy
            exact ⟨α.perm w, (α.map_wires u.1 w).1 hw, (hrep w).symm⟩
          · refine ⟨α.perm.symm w',
              (α.map_wires u.1 (α.perm.symm w')).2 (by simpa using hw'), ?_⟩
            change nodeRep C hm hC (α.perm.symm w') = y
            have hw'y' : nodeRep C hm hC w' = eqv y := hw'y
            apply eqv.injective
            rw [hrep, α.perm.apply_symm_apply, hw'y']
        | modNeg u t =>
          change y ∈ ({.modResidue u t} : Finset _) ↔
            eqv y ∈ ({.modResidue (permMod u) t} : Finset _)
          cases y <;> simp [eqv, toF, permMod.injective.eq_iff]
        | modOut u =>
          change y ∈ cc0LayeredWires C hm hC (.modOut u) ↔
            eqv y ∈ cc0LayeredWires C hm hC (.modOut (permMod u))
          cases y with
          | modNeg u' t' =>
            have heqv_neg : eqv (.modNeg u' t') = .modNeg (permMod u') t' := rfl
            rw [heqv_neg]
            simp only [cc0LayeredWires, mem_map, mem_univ, true_and]
            change (∃ a, CC0LayeredNode.modNeg u a = CC0LayeredNode.modNeg u' t') ↔
              (∃ a, CC0LayeredNode.modNeg (permMod u) a = CC0LayeredNode.modNeg (permMod u') t')
            simp [permMod.injective.eq_iff]
          | input _ =>
            simp only [cc0LayeredWires, mem_map, mem_univ, true_and, eqv, toF]
            exact ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩
          | inputCopy _ =>
            simp only [cc0LayeredWires, mem_map, mem_univ, true_and, eqv, toF]
            exact ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩
          | andGate _ =>
            simp only [cc0LayeredWires, mem_map, mem_univ, true_and, eqv, toF]
            exact ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩
          | modResidue _ _ =>
            simp only [cc0LayeredWires, mem_map, mem_univ, true_and, eqv, toF]
            exact ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩
          | modOut _ =>
            simp only [cc0LayeredWires, mem_map, mem_univ, true_and, eqv, toF]
            exact ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩ }

/-- **Lemma 3.2 (`\label{lem:layered}`, `main.tex:270-275`)**: every `CC^0[m]` circuit `C`
(`2 ≤ m`, with optional bottom `AND` gates of fan-in `≤ d₀`) converts into an equivalent
`LayeredModularCircuit` of depth `cc0LayeredDepth m C.depth = O_m(C.depth)`, size at most
`cc0LayeredSizeBound m C.size = O_m(C.size)`, modulus product at most `(cc0ModFactor m) ^ C.depth`,
and preserving `Γ`-symmetry for every subgroup `Γ ≤ S_n`. -/
theorem exists_layered_of_cc0 (C : ModularCircuit n G) (hm : 2 ≤ m)
    (hC : C.IsModAndCircuit m d₀) :
    ∃ (G' : Type u) (_ : Fintype G') (_ : DecidableEq G')
      (C' : LayeredModularCircuit n (cc0LayeredDepth m C.depth) G'),
      C'.bottomFanIn = max 1 d₀ ∧
      C'.size ≤ cc0LayeredSizeBound m C.size ∧
      (∏ j : Fin (cc0LayeredDepth m C.depth), C'.layerMod j) ≤ (cc0ModFactor m) ^ C.depth ∧
      C'.Computes C.eval ∧
      (∀ Γ : Subgroup (Equiv.Perm (Fin n)), C.IsGroupSymmetric Γ → C'.IsGroupSymmetric Γ) :=
  ⟨LayeredCarrier C m, inferInstance, inferInstance, cc0ToLayered C hm hC, rfl,
    size_cc0ToLayered_le C hm hC, prod_layerMod_cc0ToLayered_le C hm hC,
    fun x => evalNode_nodeRep C hm hC x C.output,
    fun _ hsym π hπ => ⟨liftAutoToLayered C hm hC (Classical.choice (hsym π hπ))⟩⟩

end CC0Conversion

/-! ### 4. Lemma 3.1, Theorem 1.1, Theorem 3.1, and Open Problem 2 -/

/-- `Γ`-symmetric generalization of **Lemma 3.1**: any `Γ`-symmetric
`CC^0[m]` circuit (`2 ≤ m`, `1 ≤ n`) admits a `Γ`-symmetric torus polynomial approximating `C.eval`
within `1 / (20 * n)` of degree at most `cc0TorusDegreeBound m d₀ C.depth n C.size`. -/
theorem groupSym_cc0_exists_torus_approx {n m d₀ : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    {G : Type*} [Fintype G] [DecidableEq G] {Γ : Subgroup (Equiv.Perm (Fin n))}
    (C : ModularCircuit n G) (hC : C.IsModAndCircuit m d₀) (hsym : C.IsGroupSymmetric Γ) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      IsGroupSymmetricPoly Γ P ∧
      P.totalDegree ≤ cc0TorusDegreeBound m d₀ C.depth n C.size ∧
      IsTorusApprox P C.eval (1 / (20 * (n : ℝ))) := by
  let C' := cc0ToLayered C hm hC
  have hC'_sym : C'.IsGroupSymmetric Γ :=
    fun π hπ => ⟨liftAutoToLayered C hm hC (Classical.choice (hsym π hπ))⟩
  let P := layeredTorusPoly C'
  have hP_sym : IsGroupSymmetricPoly Γ P := layeredTorusPoly_isGroupSymmetric C' hC'_sym
  have hP_app : IsTorusApprox P C.eval (1 / (20 * (n : ℝ))) := by
    have happ' := layeredTorusPoly_isTorusApprox hn C'
    have heval : C'.eval = C.eval := funext fun x => evalNode_nodeRep C hm hC x C.output
    rwa [heval] at happ'
  have hP_deg : P.totalDegree ≤ cc0TorusDegreeBound m d₀ C.depth n C.size := by
    refine (totalDegree_layeredTorusPoly_le C').trans ?_
    have hmod := prod_layerMod_cc0ToLayered_le C hm hC
    have hsize := size_cc0ToLayered_le C hm hC
    have hlog : 256 * (Nat.log 2 (C'.size + 4) + 2) ≤
        256 * (Nat.log 2 (cc0LayeredSizeBound m C.size + 4) + 2) :=
      Nat.mul_le_mul_left 256 (Nat.add_le_add_right
        (Nat.log_mono_right (Nat.add_le_add_right hsize 4)) 2)
    have hfan : max 1 C'.bottomFanIn = max 1 d₀ := by
      change max 1 (max 1 d₀) = max 1 d₀
      omega
    rw [hfan]
    unfold cc0TorusDegreeBound
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmod))
      (Nat.pow_le_pow_left hlog _)
  exact ⟨P, hP_sym, hP_deg, hP_app⟩

/-- **Lemma 3.1 (`\label{lem:main}`, `main.tex:217-221`)**: if `f : {0, 1}^n → {0, 1}` (`1 ≤ n`) is
computed by a symmetric `CC^0[m]` circuit (`2 ≤ m`) of size `s` and depth `h` (allowing bottom
`AND` gates of fan-in `≤ d₀`), then `f` has a symmetric torus polynomial approximation within
`1 / (20 * n)` of degree at most `cc0TorusDegreeBound m d₀ h n s = (log s)^{O_{m, d₀}(h)}`. -/
theorem sym_cc0_exists_sym_torus_approx {n m d₀ : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    {G : Type*} [Fintype G] [DecidableEq G] (C : ModularCircuit n G)
    (hC : C.IsModAndCircuit m d₀) (hsym : C.IsSymmetric) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.IsSymmetric ∧
      P.totalDegree ≤ cc0TorusDegreeBound m d₀ C.depth n C.size ∧
      IsTorusApprox P C.eval (1 / (20 * (n : ℝ))) := by
  obtain ⟨P, hP_sym, hP_deg, hP_app⟩ := groupSym_cc0_exists_torus_approx hn hm C hC hsym
  exact ⟨P, (isGroupSymmetricPoly_top_iff P).1 hP_sym, hP_deg, hP_app⟩

/-- **Theorem 1.1 (`\label{introthm:symcczlb}`, `main.tex:88-91`)**: quantitative size lower bound
`2^{Ω̃(n^{1 / O(h)})}` for every symmetric `CC^0[m]` circuit (`2 ≤ m`, with bottom `AND` gates of
fan-in `≤ d₀`) computing `AND_n` (`n ≥ 1`). -/
theorem sym_cc0_size_lb_and {n m d₀ : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    {G : Type*} [Fintype G] [DecidableEq G] (C : ModularCircuit n G)
    (hC : C.IsModAndCircuit m d₀) (hsym : C.IsSymmetric) (hcomp : C.Computes (andFun n)) :
    n < (cc0TorusDegreeBound m d₀ C.depth n C.size + 1) ^ 2 * (Nat.log 2 (n + 1) + 1) := by
  obtain ⟨P, hP_sym, hP_deg, hP_app⟩ := sym_cc0_exists_sym_torus_approx hn hm C hC hsym
  have heval : C.eval = andFun n := funext hcomp
  rw [heval] at hP_app
  exact (sym_torus_approx_and_degree_lb hn hP_sym hP_app).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right hP_deg 1) 2))

/-- Specialization of **Theorem 1.1** to pure symmetric `CC^0[m]` circuits (`IsPureModCircuit m`).
-/
theorem pure_sym_cc0_size_lb_and {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    {G : Type*} [Fintype G] [DecidableEq G] (C : ModularCircuit n G)
    (hC : C.IsPureModCircuit m) (hsym : C.IsSymmetric) (hcomp : C.Computes (andFun n)) :
    n < (cc0TorusDegreeBound m 1 C.depth n C.size + 1) ^ 2 * (Nat.log 2 (n + 1) + 1) :=
  sym_cc0_size_lb_and hn hm C (ModularCircuit.IsPureModCircuit.toModAndCircuit C hC 1) hsym hcomp

theorem cc0TorusDegreeBound_mono {m d₀ h₁ h₂ n s₁ s₂ : ℕ} (hm : 1 ≤ m)
    (hh : h₁ ≤ h₂) (hs : s₁ ≤ s₂) :
    cc0TorusDegreeBound m d₀ h₁ n s₁ ≤ cc0TorusDegreeBound m d₀ h₂ n s₂ := by
  unfold cc0TorusDegreeBound
  have hm_pos : 1 ≤ cc0ModFactor m := by
    have hp : 1 ≤ euclidPrimeSeq #m.primeFactors #m.primeFactors :=
      (prime_euclidPrimeSeq _ _).pos
    exact Nat.mul_pos hm (Nat.pow_pos hp)
  have hmod : (cc0ModFactor m) ^ h₁ ≤ (cc0ModFactor m) ^ h₂ :=
    Nat.pow_le_pow_right hm_pos hh
  have hsize : cc0LayeredSizeBound m s₁ ≤ cc0LayeredSizeBound m s₂ :=
    Nat.mul_le_mul_left _ hs
  have hbase : 256 * (Nat.log 2 (cc0LayeredSizeBound m s₁ + 4) + 2) ≤
      256 * (Nat.log 2 (cc0LayeredSizeBound m s₂ + 4) + 2) :=
    Nat.mul_le_mul_left 256 (Nat.add_le_add_right
      (Nat.log_mono_right (Nat.add_le_add_right hsize 4)) 2)
  have hbase_pos : 1 ≤ 256 * (Nat.log 2 (cc0LayeredSizeBound m s₂ + 4) + 2) := by omega
  have hdepth : cc0LayeredDepth m h₁ ≤ cc0LayeredDepth m h₂ :=
    Nat.mul_le_mul_left _ hh
  have hpow : (256 * (Nat.log 2 (cc0LayeredSizeBound m s₁ + 4) + 2)) ^ (cc0LayeredDepth m h₁) ≤
      (256 * (Nat.log 2 (cc0LayeredSizeBound m s₂ + 4) + 2)) ^ (cc0LayeredDepth m h₂) :=
    (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right hbase_pos hdepth)
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmod))
    hpow

private theorem pow_le_two_pow_mul_descFactorial (K : ℕ) :
    ∀ r : ℕ, 2 * r ≤ K → K ^ r ≤ 2 ^ r * K.descFactorial r
  | 0, _ => by simp
  | r + 1, hr => by
      have ih := pow_le_two_pow_mul_descFactorial K r (by omega)
      have hstep : K ≤ 2 * (K - r) := by omega
      calc K ^ (r + 1) = K * K ^ r := pow_succ' K r
        _ ≤ (2 * (K - r)) * (2 ^ r * K.descFactorial r) := Nat.mul_le_mul hstep ih
        _ = 2 ^ (r + 1) * ((K - r) * K.descFactorial r) := by rw [pow_succ']; ring
        _ = 2 ^ (r + 1) * K.descFactorial (r + 1) := by rw [Nat.descFactorial_succ]

private theorem pow_lt_two_pow_eventually (E : ℕ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, K ^ E < 2 ^ K := by
  let r := E + 1
  let C := 2 ^ r * r.factorial
  refine ⟨max (2 * r) (C + 1), fun K hK => ?_⟩
  have hrK : 2 * r ≤ K := le_of_max_le_left hK
  have hCK : C < K := Nat.lt_of_succ_le (le_of_max_le_right hK)
  have hchoose_le : K.choose r ≤ 2 ^ K := by
    rw [← Nat.sum_range_choose K]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
  have hmul : C * K ^ E < C * 2 ^ K := by
    calc C * K ^ E < K * K ^ E :=
          Nat.mul_lt_mul_of_pos_right hCK (Nat.pow_pos (by omega))
      _ = K ^ r := (pow_succ' K E).symm
      _ ≤ 2 ^ r * K.descFactorial r := pow_le_two_pow_mul_descFactorial K r hrK
      _ = 2 ^ r * (r.factorial * K.choose r) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = C * K.choose r := (mul_assoc _ _ _).symm
      _ ≤ C * 2 ^ K := Nat.mul_le_mul_left C hchoose_le
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Asymptotic superpolynomial form of **Theorem 1.1 (`\label{introthm:symcczlb}`,
`main.tex:88-91`)**: for any fixed modulus `m ≥ 2`, bottom `AND` fan-in `d₀`, depth bound `h`,
and polynomial exponent `c`, every sufficiently large symmetric `CC^0[m]` circuit of depth `≤ h`
computing `AND_n` has size strictly greater than `n ^ c`. -/
theorem sym_cc0_not_poly_size_and {m d₀ h c : ℕ} (hm : 2 ≤ m) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G : Type) [Fintype G] [DecidableEq G] (C : ModularCircuit n G),
      C.IsModAndCircuit m d₀ → C.IsSymmetric → C.depth ≤ h → C.Computes (andFun n) →
        n ^ c < C.size := by
  let D := cc0LayeredDepth m h
  let A := 2 * #m.primeFactors + 6
  let Bcoef := 256 * (A + 2 * c + 2)
  let Fcoef := max 1 d₀ * (cc0ModFactor m) ^ h * 9 * Bcoef ^ D + 1
  let Mconst := 3 * Fcoef ^ 2
  let Econst := 2 * (D + 1) + 1
  obtain ⟨K₀, hK₀⟩ := pow_lt_two_pow_eventually (Econst + 1)
  let K₁ := max (max K₀ (Mconst + 1)) 1
  refine ⟨2 ^ K₁, fun n hn G _ _ C hC hsym hdepth hcomp => ?_⟩
  by_contra hsize_gt
  push Not at hsize_gt
  have hK₁_pos : 1 ≤ K₁ := le_max_right _ _
  have hn2 : 2 ≤ n := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ K₁ := Nat.pow_le_pow_right (by decide) hK₁_pos
      _ ≤ n := hn
  set K := Nat.log 2 n
  have hK₁_le : K₁ ≤ K := by
    calc K₁ = Nat.log 2 (2 ^ K₁) := (Nat.log_pow (by decide) K₁).symm
      _ ≤ Nat.log 2 n := Nat.log_mono_right hn
  have hK_pos : 1 ≤ K := hK₁_pos.trans hK₁_le
  have hK₀_le : K₀ ≤ K := (le_of_max_le_left (le_of_max_le_left hK₁_le))
  have hMK : Mconst < K := Nat.lt_of_succ_le (le_of_max_le_right (le_of_max_le_left hK₁_le))
  have h2K_le : 2 ^ K ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hn_le_2K : n ≤ 2 ^ (2 * K) :=
    hn_lt.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  -- Bound `1 + layeredTorusErrExp n ≤ 9 * K`.
  have herr_le : 1 + layeredTorusErrExp n ≤ 9 * K := by
    have h20 : 20 * n ≤ 2 ^ (K + 6) := by
      calc 20 * n ≤ 32 * 2 ^ (K + 1) := Nat.mul_le_mul (by decide) hn_lt.le
        _ = 2 ^ (K + 6) := by rw [show 32 = 2 ^ 5 by decide, ← pow_add]; congr 1; omega
    have hexp := layeredTorusErrExp_le_of_pow_bound (by omega : 1 ≤ n) h20
    omega
  -- Bound `Nat.log 2 (cc0LayeredSizeBound m (n ^ c) + 4) + 2 ≤ (A + 2 * c + 2) * K`.
  have hsz_log : Nat.log 2 (cc0LayeredSizeBound m (n ^ c) + 4) + 2 ≤ (A + 2 * c + 2) * K := by
    have hnc_pos : 1 ≤ n ^ c := Nat.one_le_pow _ _ (by omega)
    have hnc_le : n ^ c ≤ 2 ^ (2 * c * K) := by
      calc n ^ c ≤ (2 ^ (2 * K)) ^ c := Nat.pow_le_pow_left hn_le_2K c
        _ = 2 ^ (2 * c * K) := by rw [← pow_mul]; congr 1; ring
    have hA_pow : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
    have harg : cc0LayeredSizeBound m (n ^ c) + 4 ≤ 2 ^ (A + 2 * c * K) := by
      calc cc0LayeredSizeBound m (n ^ c) + 4
          = (2 * #m.primeFactors + 2) * n ^ c + 4 * 1 := by unfold cc0LayeredSizeBound; ring
        _ ≤ (2 * #m.primeFactors + 2) * n ^ c + 4 * n ^ c :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 4 hnc_pos) _
        _ = A * n ^ c := by dsimp only [A]; ring
        _ ≤ 2 ^ A * 2 ^ (2 * c * K) := Nat.mul_le_mul hA_pow hnc_le
        _ = 2 ^ (A + 2 * c * K) := (pow_add 2 A (2 * c * K)).symm
    have hlog_arg : Nat.log 2 (cc0LayeredSizeBound m (n ^ c) + 4) ≤ A + 2 * c * K :=
      (Nat.log_mono_right harg).trans_eq (Nat.log_pow (by decide) _)
    have hAK : A + 2 ≤ (A + 2) * K := Nat.le_mul_of_pos_right (A + 2) hK_pos
    nlinarith
  have hBpow : (256 * (Nat.log 2 (cc0LayeredSizeBound m (n ^ c) + 4) + 2)) ^ D ≤
      Bcoef ^ D * K ^ D := by
    calc (256 * (Nat.log 2 (cc0LayeredSizeBound m (n ^ c) + 4) + 2)) ^ D
        ≤ (Bcoef * K) ^ D := by
          refine Nat.pow_le_pow_left ?_ D
          calc 256 * (Nat.log 2 (cc0LayeredSizeBound m (n ^ c) + 4) + 2)
              ≤ 256 * ((A + 2 * c + 2) * K) := Nat.mul_le_mul_left 256 hsz_log
            _ = Bcoef * K := (mul_assoc _ _ _).symm
      _ = Bcoef ^ D * K ^ D := mul_pow Bcoef K D
  have hdeg_le : cc0TorusDegreeBound m d₀ C.depth n C.size + 1 ≤ Fcoef * K ^ (D + 1) := by
    have hmono := cc0TorusDegreeBound_mono (m := m) (d₀ := d₀) (n := n)
      (by omega) hdepth hsize_gt
    have h1 : cc0TorusDegreeBound m d₀ h n (n ^ c) ≤
        (max 1 d₀ * (cc0ModFactor m) ^ h * 9 * Bcoef ^ D) * K ^ (D + 1) := by
      unfold cc0TorusDegreeBound
      change max 1 d₀ * (cc0ModFactor m) ^ h * (1 + layeredTorusErrExp n) *
          (256 * (Nat.log 2 (cc0LayeredSizeBound m (n ^ c) + 4) + 2)) ^ D ≤ _
      calc max 1 d₀ * (cc0ModFactor m) ^ h * (1 + layeredTorusErrExp n) *
            (256 * (Nat.log 2 (cc0LayeredSizeBound m (n ^ c) + 4) + 2)) ^ D
          ≤ max 1 d₀ * (cc0ModFactor m) ^ h * (9 * K) * (Bcoef ^ D * K ^ D) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ herr_le) hBpow
        _ = (max 1 d₀ * (cc0ModFactor m) ^ h * 9 * Bcoef ^ D) * (K * K ^ D) := by ring
        _ = (max 1 d₀ * (cc0ModFactor m) ^ h * 9 * Bcoef ^ D) * K ^ (D + 1) := by
            rw [pow_succ']
    have hKD_pos : 1 ≤ K ^ (D + 1) := Nat.one_le_pow _ _ hK_pos
    calc cc0TorusDegreeBound m d₀ C.depth n C.size + 1
        ≤ cc0TorusDegreeBound m d₀ h n (n ^ c) + 1 := Nat.add_le_add_right hmono 1
      _ ≤ (max 1 d₀ * (cc0ModFactor m) ^ h * 9 * Bcoef ^ D) * K ^ (D + 1) + K ^ (D + 1) :=
          Nat.add_le_add h1 hKD_pos
      _ = Fcoef * K ^ (D + 1) := by dsimp only [Fcoef]; ring
  have hlog_n1 : Nat.log 2 (n + 1) + 1 ≤ 3 * K := by
    have hn1_le : n + 1 ≤ 2 ^ (K + 1) := hn_lt
    have hln : Nat.log 2 (n + 1) ≤ K + 1 :=
      (Nat.log_mono_right hn1_le).trans_eq (Nat.log_pow (by decide) _)
    omega
  have hlb := sym_cc0_size_lb_and (by omega : 1 ≤ n) hm C hC hsym hcomp
  have hrhs_le : (cc0TorusDegreeBound m d₀ C.depth n C.size + 1) ^ 2 * (Nat.log 2 (n + 1) + 1) ≤
      Mconst * K ^ Econst := by
    calc (cc0TorusDegreeBound m d₀ C.depth n C.size + 1) ^ 2 * (Nat.log 2 (n + 1) + 1)
        ≤ (Fcoef * K ^ (D + 1)) ^ 2 * (3 * K) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hdeg_le 2) hlog_n1
      _ = (3 * Fcoef ^ 2) * ((K ^ (D + 1)) ^ 2 * K) := by rw [mul_pow]; ring
      _ = Mconst * K ^ Econst := by
          dsimp only [Mconst, Econst]
          rw [← pow_mul, ← pow_succ, show (D + 1) * 2 + 1 = 2 * (D + 1) + 1 by ring]
  have hcontr : n < n := by
    calc n < (cc0TorusDegreeBound m d₀ C.depth n C.size + 1) ^ 2 * (Nat.log 2 (n + 1) + 1) := hlb
      _ ≤ Mconst * K ^ Econst := hrhs_le
      _ < K * K ^ Econst :=
          Nat.mul_lt_mul_of_pos_right hMK (Nat.pow_pos hK_pos)
      _ = K ^ (Econst + 1) := (pow_succ' K Econst).symm
      _ < 2 ^ K := hK₀ K hK₀_le
      _ ≤ n := h2K_le
  exact lt_irrefl n hcontr

/-- **Open Problem 2 (`main.tex:677-689`)**: for any subgroup `Γ ≤ S_n` collapsing to `S_k`
(`1 ≤ k`) under restriction `r : VarRestriction n k`, every `Γ`-symmetric `CC^0[m]` circuit
(`2 ≤ m`, `1 ≤ n`) computing `AND_n` satisfies the size lower bound induced by `AND_k`. -/
theorem cc0_size_lb_and_of_collapsesToSym {n k m d₀ : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hm : 2 ≤ m) {G : Type*} [Fintype G] [DecidableEq G]
    {Γ : Subgroup (Equiv.Perm (Fin n))} {r : VarRestriction n k} (hcol : CollapsesToSym Γ r)
    (C : ModularCircuit n G) (hC : C.IsModAndCircuit m d₀) (hsym : C.IsGroupSymmetric Γ)
    (hcomp : C.Computes (andFun n)) :
    k < (cc0TorusDegreeBound m d₀ C.depth n C.size + 1) ^ 2 * (Nat.log 2 (k + 1) + 1) := by
  obtain ⟨P, hP_sym, hP_deg, hP_app⟩ := groupSym_cc0_exists_torus_approx hn hm C hC hsym
  have heval : C.eval = andFun n := funext hcomp
  rw [heval] at hP_app
  obtain ⟨hR_sym, hR_deg, hR_app⟩ := hcol.exists_sym_torus_approx_and hk hP_sym hP_app
  have htot : (r.restrictPoly P).totalDegree ≤ cc0TorusDegreeBound m d₀ C.depth n C.size :=
    hR_deg.trans hP_deg
  exact (sym_torus_approx_and_degree_lb hk hR_sym hR_app).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right htot 1) 2))

private theorem one_le_list_prod : ∀ {ks : List ℕ}, (∀ k ∈ ks, 1 ≤ k) → 1 ≤ ks.prod
  | [], _ => by simp
  | k :: ks, hpos => by
      rw [List.prod_cons]
      exact Nat.mul_pos (hpos k List.mem_cons_self)
        (one_le_list_prod fun k' hk' => hpos k' (List.mem_cons_of_mem k hk'))

private theorem le_foldr_max : ∀ {ks : List ℕ} {k : ℕ}, k ∈ ks → k ≤ ks.foldr max 0
  | [], _, hk => absurd hk List.not_mem_nil
  | k₀ :: ks, k, hk => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 hk with rfl | htail
      · exact le_max_left k _
      · exact (le_foldr_max htail).trans (le_max_right k₀ _)

private theorem foldr_max_mem : ∀ {ks : List ℕ}, ks ≠ [] → ks.foldr max 0 ∈ ks
  | [], hne => absurd rfl hne
  | [k], _ => by simp
  | k :: k' :: ks, _ => by
      rw [List.foldr_cons]
      have hmem := foldr_max_mem (List.cons_ne_nil k' ks)
      rcases max_cases k ((k' :: ks).foldr max 0) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact List.mem_cons_self
      · rw [h]; exact List.mem_cons_of_mem k hmem

namespace NestedBlockTree

/-- Every nested block tree `𝒯^k_n` has at least `1` leaf (`n ≥ 1`). -/
theorem pos_leaves {n : ℕ} (T : NestedBlockTree n) : 1 ≤ n := by
  rw [← T.prod_branching]
  exact one_le_list_prod T.branching_pos

/-- Maximum branching factor `max_{k' ∈ k} k'` of a nested block tree (`0` if `branching = []`). -/
@[expose] def maxBranching {n : ℕ} (T : NestedBlockTree n) : ℕ :=
  T.branching.foldr max 0

theorem le_maxBranching {n : ℕ} (T : NestedBlockTree n) {k : ℕ} (hk : k ∈ T.branching) :
    k ≤ T.maxBranching :=
  le_foldr_max hk

theorem maxBranching_mem {n : ℕ} (T : NestedBlockTree n) (hne : T.branching ≠ []) :
    T.maxBranching ∈ T.branching :=
  foldr_max_mem hne

end NestedBlockTree

/-- Branching-member form of **Theorem 3.1 (`\label{thm:nestedsymlb}`, `main.tex:493-496`)**: for
every branching factor `k ∈ T.branching` of a nested block tree `T : NestedBlockTree n`, any
`T.group`-symmetric `CC^0[m]` circuit (`2 ≤ m`) computing `AND_n` satisfies the `AND_k` size lower
bound. -/
theorem nested_block_sym_cc0_size_lb_and_of_mem {n m d₀ k : ℕ} (hm : 2 ≤ m)
    (T : NestedBlockTree n) (hk : k ∈ T.branching)
    {G : Type*} [Fintype G] [DecidableEq G] (C : ModularCircuit n G)
    (hC : C.IsModAndCircuit m d₀) (hsym : C.IsGroupSymmetric T.group)
    (hcomp : C.Computes (andFun n)) :
    k < (cc0TorusDegreeBound m d₀ C.depth n C.size + 1) ^ 2 * (Nat.log 2 (k + 1) + 1) := by
  obtain ⟨r, hcol⟩ := T.exists_collapsesToSym hk
  exact cc0_size_lb_and_of_collapsesToSym T.pos_leaves (T.branching_pos k hk) hm hcol C hC hsym
    hcomp

/-- **Theorem 3.1 (`\label{thm:nestedsymlb}`, `main.tex:493-496`)**: any `Γ^k_n`-symmetric
`CC^0[m]` circuit (`2 ≤ m`, with bottom `AND` gates of fan-in `≤ d₀`) computing `AND_n` satisfies
`k < (cc0TorusDegreeBound m d₀ C.depth n C.size + 1) ^ 2 * (⌊log₂(k + 1)⌋ + 1)` where
`k = max_{k' ∈ k} k' = T.maxBranching`, i.e., `s = 2^{Ω̃(k^{1 / O(h)})}`. -/
theorem nested_block_sym_cc0_size_lb_and {n m d₀ : ℕ} (hm : 2 ≤ m) (T : NestedBlockTree n)
    {G : Type*} [Fintype G] [DecidableEq G] (C : ModularCircuit n G)
    (hC : C.IsModAndCircuit m d₀) (hsym : C.IsGroupSymmetric T.group)
    (hcomp : C.Computes (andFun n)) :
    T.maxBranching <
      (cc0TorusDegreeBound m d₀ C.depth n C.size + 1) ^ 2 *
        (Nat.log 2 (T.maxBranching + 1) + 1) := by
  by_cases hne : T.branching = []
  · have h0 : T.maxBranching = 0 := by simp [NestedBlockTree.maxBranching, hne]
    rw [h0]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  · exact nested_block_sym_cc0_size_lb_and_of_mem hm T (T.maxBranching_mem hne) C hC hsym hcomp

/-! ### 5. Lemma 5.1: symmetric linear-size constant-depth layered circuit for `MOD_m` -/

/-- Canonical depth-`1` symmetric `ModularCircuit` computing `modZeroFun m n` (`MOD_m`). -/
def modZeroCircuit (m n : ℕ) : ModularCircuit n (Fin n ⊕ Unit) where
  inputs := Function.Embedding.inl
  output := Sum.inr ()
  op
    | .inl _ => .input
    | .inr () => .modGate m
  wires
    | .inl _ => ∅
    | .inr () => (univ : Finset (Fin n)).map Function.Embedding.inl
  op_inputs _ := rfl
  inputs_of_op g hg :=
    match g with
    | .inl i => ⟨i, rfl⟩
    | .inr () => absurd hg NodeOp.noConfusion
  wires_inputs _ := rfl
  level
    | .inl _ => 0
    | .inr () => 1
  level_inputs _ := rfl
  level_pos_of_ne_input g hg :=
    match g with
    | .inl _ => absurd rfl hg
    | .inr () => le_rfl
  level_lt_of_mem_wires {g _} hg' :=
    match g with
    | .inl _ => absurd hg' (notMem_empty _)
    | .inr () => by
        obtain ⟨_, _, rfl⟩ := mem_map.1 hg'
        exact Nat.zero_lt_one

private theorem size_modZeroCircuit (m n : ℕ) : (modZeroCircuit m n).size = n + 1 := by
  rw [← (modZeroCircuit m n).card_carrier_eq_size]
  simp

private theorem depth_modZeroCircuit (m n : ℕ) : (modZeroCircuit m n).depth = 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun g _ => ?_
    rcases g with _ | ⟨⟩
    · exact Nat.zero_le 1
    · exact le_rfl
  · exact Finset.le_sup (f := (modZeroCircuit m n).level) (b := Sum.inr ()) (mem_univ _)

private theorem isPureModCircuit_modZeroCircuit (m n : ℕ) :
    (modZeroCircuit m n).IsPureModCircuit m := fun g => by
  rcases g with _ | ⟨⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem computes_modZeroCircuit (m n : ℕ) :
    (modZeroCircuit m n).Computes (modZeroFun m n) := fun x => by
  change (modZeroCircuit m n).evalNode x (.inr ()) = modZeroFun m n x
  rw [(modZeroCircuit m n).evalNode_modGate x (m := m) rfl]
  have hcard : #(((modZeroCircuit m n).wires (.inr ())).filter
      fun g' => (modZeroCircuit m n).evalNode x g' = true) = Cslib.BitString.weight x := by
    change #(((univ : Finset (Fin n)).map Function.Embedding.inl).filter
        fun g' => (modZeroCircuit m n).evalNode x g' = true) = _
    rw [filter_map, card_map]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
    exact iff_of_eq (congr_arg (· = true) ((modZeroCircuit m n).evalNode_input x i))
  rw [hcard]
  rfl

private theorem isSymmetric_modZeroCircuit (m n : ℕ) :
    (modZeroCircuit m n).IsSymmetric := fun π _ =>
  ⟨{ perm := Equiv.sumCongr π (Equiv.refl Unit)
     map_inputs := fun _ => rfl
     map_output := rfl
     map_op := fun g => by rcases g with _ | ⟨⟩ <;> rfl
     map_wires := fun g g' => by
       rcases g with _ | ⟨⟩ <;> rcases g' with _ | ⟨⟩ <;>
         simp [modZeroCircuit] }⟩

/-- **Lemma 5.1 (`\label{lem:modmconvert}`, `main.tex:579-583`)**: for every `m ≥ 2` and `n`,
there exists a symmetric `LayeredModularCircuit` computing `MOD_m` (`modZeroFun m n`) of modular
depth `#m.primeFactors + 2 = O_r(1)`, bottom `AND` fan-in `1`, size at most
`cc0LayeredSizeBound m (n + 1) = (2 * #m.primeFactors + 2) * (n + 1) = O_r(n)`, and layer-modulus
product at most `cc0ModFactor m = O_r(m)`. -/
theorem modm_exists_sym_layered_circuit (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (G' : Type) (_ : Fintype G') (_ : DecidableEq G')
      (C' : LayeredModularCircuit n (#m.primeFactors + 2) G'),
      C'.bottomFanIn = 1 ∧
      C'.size ≤ cc0LayeredSizeBound m (n + 1) ∧
      (∏ j : Fin (#m.primeFactors + 2), C'.layerMod j) ≤ cc0ModFactor m ∧
      C'.Computes (modZeroFun m n) ∧
      C'.IsSymmetric := by
  let C := modZeroCircuit m n
  have hC : C.IsModAndCircuit m 1 :=
    ModularCircuit.IsPureModCircuit.toModAndCircuit C (isPureModCircuit_modZeroCircuit m n) 1
  have hdepth : #m.primeFactors + 2 = cc0LayeredDepth m C.depth := by
    simp [cc0LayeredDepth, C, depth_modZeroCircuit]
  rw [hdepth]
  refine ⟨LayeredCarrier C m, inferInstance, inferInstance, cc0ToLayered C hm hC, rfl, ?_, ?_, ?_,
    ?_⟩
  · simpa [C, size_modZeroCircuit] using size_cc0ToLayered_le C hm hC
  · simpa [C, depth_modZeroCircuit] using prod_layerMod_cc0ToLayered_le C hm hC
  · intro x
    exact (evalNode_nodeRep C hm hC x C.output).trans (computes_modZeroCircuit m n x)
  · intro π hπ
    exact ⟨liftAutoToLayered C hm hC (Classical.choice (isSymmetric_modZeroCircuit m n π hπ))⟩

end Papers.arxiv_2607_10236
