module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.SimplicialEhrhart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2606_21363.PolytopeAsymptotics
public import Papers.arxiv_2606_21363.ZombiePolytope

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Combinatorics.LatticePolytope.NormalizedVolume
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Ehrhart Quasi-Polynomiality and Polytope Rationality

Full multi-residue Ehrhart quasi-polynomiality for rational polytopes in `Fin n → ℝ`, explicit
rational vertex representation and full-dimensionality of `projectedConeSimplex V` whenever `V`
has an efficient block, Proposition 6.5 (`prop:ehrhart`) across all congruence classes modulo `q`,
and a concrete instantiation on `twoAtomSchema` for `arXiv:2606.21363v1` under standard Lean
axioms.

## Main declarations

* `ehrhart_rationalPolytope_quasiPoly`: for any `q > 0` and nonempty rational polytope `P` with
  `(q : ℝ) • P = latticePolytope Vtx`, every residue class `r : Fin q` agrees with a polynomial
  `P_r` of degree at most `affineDim P`, with `X^n`-coefficient `volume.real P` when `dim = n`.
* `affineDim_projectedConeSimplex`: `affineDim (projectedConeSimplex V) = n` under
  `∃ j₀, IsEfficientBlock V j₀`.
* `coneProjVertex`, `coneEdgeVertex`, `coneRatVerts`, `coneCommonDenom`, `coneIntVerts`,
  `projectedConeSimplex_eq_rational_latticePolytope`: explicit rational vertex decomposition and
  clearing of denominators proving `(q : ℝ) • projectedConeSimplex V = latticePolytope Vtx`.
* `ehrhart_projectedConeSimplex`: full Proposition 6.5 across all residue classes `r : Fin q`,
  proving `P_r.natDegree = n` and `P_r.coeff n = (1 - asymptoticZombieFraction V) / n!`.
* `twoAtomSchema_ehrhart_quasiPoly`: concrete instantiation on `twoAtomSchema`.

## Source correspondence (`skeleton.tex`, `\label{sec:polytope}`)

* `\label{prop:ehrhart}`: `ehrhart_rationalPolytope_quasiPoly`, `affineDim_projectedConeSimplex`,
  `projectedConeSimplex_eq_rational_latticePolytope`, `ehrhart_projectedConeSimplex`,
  `twoAtomSchema_ehrhart_quasiPoly`.

## Formalization notes

* `prop:ehrhart` states period `lcm(v_1, ..., v_p)` and degree `m - 1`; `ErrataWitnessesPolytope`
  exhibits counterexamples to that specific period (`periodConfig`) and unconditional degree. On
  `projectedConeSimplex V` with an efficient block, full quasi-polynomiality holds for every
  residue modulo the vertex denominator `q`, with exact degree `n = m - 1` and leading coefficient
  `(1 - z_∞) / n!`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Pointwise Polynomial

namespace Papers.arxiv_2606_21363

/-! ### Section 1: Rational Ehrhart Quasi-Polynomiality Across All Residues -/

section RationalEhrhartQuasiPoly

private lemma rational_latticeSet_eq {ι : Type*} {Q : Set (ι → ℝ)} {q m : ℕ}
    (hq : 0 < q) (hm : 0 < m) :
    LatticePolytope.latticeSet ((q : ℝ)⁻¹ • Q) m =
      {z : ι → ℤ | (fun i ↦ (q : ℤ) * z i) ∈ LatticePolytope.latticeSet Q m} := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  ext z; simp only [LatticePolytope.mem_latticeSet, Set.mem_ofPred_eq, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hmy⟩
    refine ⟨y, hy, funext fun i ↦ ?_⟩
    have hi := congrFun hmy i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [Int.cast_mul, Int.cast_natCast, ← hi]; field_simp [hq0]
  · rintro ⟨y, hy, hqy⟩
    refine ⟨(q : ℝ)⁻¹ • y, ⟨y, hy, rfl⟩, funext fun i ↦ ?_⟩
    have hi := congrFun hqy i
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast] at hi ⊢
    rw [mul_left_comm, hi, inv_mul_cancel_left₀ hq0]

private lemma rational_simplex_residue_poly {ι : Type*} [Finite ι] {S : Finset (ι → ℤ)}
    (hS : S.Nonempty) (hAff : AffineIndependent ℝ (fun v : S ↦ LatticePolytope.intCast v.1))
    {q r : ℕ} (hr0 : 0 < r) (hrq : r < q) :
    ∃ p : ℝ[X], p.natDegree ≤ LatticePolytope.affineDim (LatticePolytope.latticePolytope S) ∧
      ∀ k : ℕ,
        (LatticePolytope.ehrCount ((q : ℝ)⁻¹ • LatticePolytope.latticePolytope S) (k * q + r) :
            ℝ) =
          p.eval (k : ℝ) := by
  classical
  have := Fintype.ofFinite ι
  have hq : 0 < q := hr0.trans hrq
  let d : ℕ := LatticePolytope.affineDim (LatticePolytope.latticePolytope S)
  have hd_card : d + 1 = S.card :=
    LatticePolytope.affineDim_latticePolytope_of_affineIndependent hS hAff
  let e : S ≃ Fin (d + 1) :=
    (Fintype.equivFin S).trans (Equiv.cast (by rw [Fintype.card_coe, hd_card]))
  let Pfin := (LatticePolytope.finite_halfOpenParallelepiped S).toFinset
  let PB := Pfin ×ˢ (Finset.univ : Finset (S → Fin q))
  let cFun : (Option ι → ℤ) × (S → Fin q) → ℕ :=
    fun pb ↦ ((pb.1 none).toNat + ∑ v : S, (pb.2 v).1) / q
  let validPB := PB.filter fun pb ↦
    ((pb.1 none).toNat + ∑ v : S, (pb.2 v).1) % q = r ∧
      ∀ i : ι, (q : ℤ) ∣ (pb.1 (some i) + ∑ v : S, ((pb.2 v).1 : ℤ) * v.1 i)
  have hcFun_le : ∀ pb ∈ validPB, cFun pb ≤ d := fun pb hpb ↦ by
    have hpb0 := (Finset.mem_filter.mp hpb).1
    have hp_mem : pb.1 ∈ LatticePolytope.halfOpenParallelepiped S :=
      (LatticePolytope.finite_halfOpenParallelepiped S).mem_toFinset.mp
        (Finset.mem_product.mp hpb0).1
    have hp_nn : 0 ≤ pb.1 none :=
      LatticePolytope.height_nonneg_of_mem_halfOpenParallelepiped hp_mem
    have hp_lt : pb.1 none < (S.card : ℤ) :=
      LatticePolytope.height_lt_card_of_mem_halfOpenParallelepiped hS hp_mem
    have hnone_le : (pb.1 none).toNat ≤ d := by omega
    have hsum_le : ∑ v : S, (pb.2 v).1 ≤ S.card * (q - 1) := by
      have hterm : ∀ v : S, (pb.2 v).1 ≤ q - 1 := fun v ↦ Nat.le_pred_of_lt (pb.2 v).2
      calc
        ∑ v : S, (pb.2 v).1 ≤ ∑ _v : S, (q - 1) := Finset.sum_le_sum fun v _ ↦ hterm v
        _ = S.card * (q - 1) := by simp
    have hsum_le' : ∑ v : S, (pb.2 v).1 ≤ (d + 1) * (q - 1) := hd_card ▸ hsum_le
    have hnum_lt : (pb.1 none).toNat + ∑ v : S, (pb.2 v).1 < q * (d + 1) := by
      have hmul : (d + 1) * (q - 1) + (d + 1) = q * (d + 1) := by
        calc
          (d + 1) * (q - 1) + (d + 1) = (d + 1) * (q - 1 + 1) := by ring
          _ = q * (d + 1) := by rw [Nat.sub_add_cancel hq, mul_comm]
      omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hnum_lt)
  have hcount : ∀ k : ℕ,
      LatticePolytope.ehrCount ((q : ℝ)⁻¹ • LatticePolytope.latticePolytope S) (k * q + r) =
        ∑ pb ∈ validPB, if cFun pb ≤ k then (k - cFun pb + d).choose d else 0 := fun k ↦ by
    let m : ℕ := k * q + r
    have hm : 0 < m := Nat.add_pos_right _ hr0
    have hset : LatticePolytope.latticeSet ((q : ℝ)⁻¹ • LatticePolytope.latticePolytope S) m =
        {z : ι → ℤ | (fun i ↦ (q : ℤ) * z i) ∈
          LatticePolytope.latticeSet (LatticePolytope.latticePolytope S) m} :=
      rational_latticeSet_eq hq hm
    let ZSet := {z : ι → ℤ // (fun i ↦ (q : ℤ) * z i) ∈
      LatticePolytope.latticeSet (LatticePolytope.latticePolytope S) m}
    let MSet := {pn : LatticePolytope.halfOpenParallelepiped S × (S → ℕ) //
      (pn.1.1 none).toNat + ∑ v : S, pn.2 v = m ∧
        ∀ i : ι, (q : ℤ) ∣ (pn.1.1 (some i) + ∑ v : S, (pn.2 v : ℤ) * v.1 i)}
    have hZM : ZSet ≃ MSet :=
      { toFun := fun z ↦
          let pn :=
            (LatticePolytope.simplexLatticeEquiv hS hAff m).symm ⟨fun i ↦ (q : ℤ) * z.1 i, z.2⟩
          ⟨pn.1, pn.2, fun i ↦ ⟨z.1 i, by
            have hco := LatticePolytope.simplexLatticeEquiv_apply_coe hS hAff m pn i
            have hsym := congrFun (congrArg Subtype.val
              ((LatticePolytope.simplexLatticeEquiv hS hAff m).apply_symm_apply
                ⟨fun i ↦ (q : ℤ) * z.1 i, z.2⟩)) i
            dsimp only at hsym
            exact hco.symm.trans hsym⟩⟩
        invFun := fun pn ↦
          ⟨fun i ↦ (pn.1.1.1 (some i) + ∑ v : S, (pn.1.2 v : ℤ) * v.1 i) / (q : ℤ), by
            let w := LatticePolytope.simplexLatticeEquiv hS hAff m ⟨pn.1, pn.2.1⟩
            have hweq : (fun i ↦ (q : ℤ) * ((pn.1.1.1 (some i) +
                ∑ v : S, (pn.1.2 v : ℤ) * v.1 i) / (q : ℤ))) = w.1 := funext fun i ↦ by
              rw [Int.mul_ediv_cancel' (pn.2.2 i)]
              exact (LatticePolytope.simplexLatticeEquiv_apply_coe hS hAff m ⟨pn.1, pn.2.1⟩ i).symm
            exact hweq ▸ w.2⟩
        left_inv := fun z ↦ Subtype.ext (funext fun i ↦ by
          have hq0 : (q : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hq.ne'
          let pn :=
            (LatticePolytope.simplexLatticeEquiv hS hAff m).symm ⟨fun i ↦ (q : ℤ) * z.1 i, z.2⟩
          have hco := LatticePolytope.simplexLatticeEquiv_apply_coe hS hAff m pn i
          have hsym := congrFun (congrArg Subtype.val
            ((LatticePolytope.simplexLatticeEquiv hS hAff m).apply_symm_apply
              ⟨fun i ↦ (q : ℤ) * z.1 i, z.2⟩)) i
          dsimp only at hsym
          change (pn.1.1.1 (some i) + ∑ v : S, (pn.1.2 v : ℤ) * v.1 i) / (q : ℤ) = z.1 i
          rw [hco.symm.trans hsym, Int.mul_ediv_cancel_left _ hq0])
        right_inv := fun pn ↦ by
          apply Subtype.ext
          dsimp only
          let w := LatticePolytope.simplexLatticeEquiv hS hAff m ⟨pn.1, pn.2.1⟩
          have hweq : (fun i ↦ (q : ℤ) * ((pn.1.1.1 (some i) +
              ∑ v : S, (pn.1.2 v : ℤ) * v.1 i) / (q : ℤ))) = w.1 := funext fun i ↦ by
            rw [Int.mul_ediv_cancel' (pn.2.2 i)]
            exact (LatticePolytope.simplexLatticeEquiv_apply_coe hS hAff m ⟨pn.1, pn.2.1⟩ i).symm
          have hcoe : (⟨fun i ↦ (q : ℤ) * ((pn.1.1.1 (some i) +
              ∑ v : S, (pn.1.2 v : ℤ) * v.1 i) / (q : ℤ)), hweq ▸ w.2⟩ :
              LatticePolytope.latticeSet (LatticePolytope.latticePolytope S) m) = w :=
            Subtype.ext hweq
          exact congrArg Subtype.val <|
            (congrArg (LatticePolytope.simplexLatticeEquiv hS hAff m).symm hcoe).trans
              ((LatticePolytope.simplexLatticeEquiv hS hAff m).symm_apply_apply ⟨pn.1, pn.2.1⟩) }
    let slice : (Option ι → ℤ) × (S → Fin q) → Type _ := fun pb ↦
      {x : Fin (d + 1) → ℕ // cFun pb + ∑ i, x i = k}
    have hMSig : MSet ≃ Σ pb : validPB, slice pb.1 :=
      { toFun := fun ⟨⟨⟨p, hp⟩, n⟩, hm_eq, hdvd⟩ ↦
          let b : S → Fin q := fun v ↦ ⟨n v % q, Nat.mod_lt _ hq⟩
          let x : Fin (d + 1) → ℕ := fun i ↦ n (e.symm i) / q
          have hsplit : ∀ v : S, n v = q * (n v / q) + (b v).1 := fun v ↦
            (Nat.div_add_mod (n v) q).symm
          have hsum_n : ∑ v : S, n v = q * ∑ v : S, n v / q + ∑ v : S, (b v).1 := by
            calc
              ∑ v : S, n v = ∑ v : S, (q * (n v / q) + (b v).1) :=
                Finset.sum_congr rfl fun v _ ↦ hsplit v
              _ = (∑ v : S, q * (n v / q)) + ∑ v : S, (b v).1 := Finset.sum_add_distrib
              _ = q * (∑ v : S, n v / q) + ∑ v : S, (b v).1 := by rw [← Finset.mul_sum]
          have hsum_x : ∑ i : Fin (d + 1), x i = ∑ v : S, n v / q := by
            simpa [x, Function.comp_def] using Equiv.sum_comp e.symm (fun v ↦ n v / q)
          have hdiv_all : ∀ i : ι, (q : ℤ) ∣
              (p (some i) + ∑ v : S, ((b v).1 : ℤ) * v.1 i) := fun i ↦ by
            have hrel : p (some i) + ∑ v : S, (n v : ℤ) * v.1 i =
                (p (some i) + ∑ v : S, ((b v).1 : ℤ) * v.1 i) +
                  (q : ℤ) * ∑ v : S, ((n v / q : ℕ) : ℤ) * v.1 i := by
              have hsplitZ : ∀ v : S, (n v : ℤ) * v.1 i =
                  ((b v).1 : ℤ) * v.1 i + (q : ℤ) * (((n v / q : ℕ) : ℤ) * v.1 i) := fun v ↦ by
                have hv : (n v : ℤ) = (q : ℤ) * ((n v / q : ℕ) : ℤ) + ((b v).1 : ℤ) := by
                  exact_mod_cast hsplit v
                rw [hv]; ring
              calc
                p (some i) + ∑ v : S, (n v : ℤ) * v.1 i
                  = p (some i) + ∑ v : S,
                      (((b v).1 : ℤ) * v.1 i + (q : ℤ) * (((n v / q : ℕ) : ℤ) * v.1 i)) := by
                    congr 1; exact Finset.sum_congr rfl fun v _ ↦ hsplitZ v
                _ = (p (some i) + ∑ v : S, ((b v).1 : ℤ) * v.1 i) +
                      (q : ℤ) * ∑ v : S, ((n v / q : ℕ) : ℤ) * v.1 i := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc]
            exact (Int.dvd_add_left (dvd_mul_right _ _)).mp (hrel ▸ hdvd i)
          have hmod : ((p none).toNat + ∑ v : S, (b v).1) % q = r := by
            dsimp only at hm_eq
            simp only [m] at hm_eq
            have hm' :
                (p none).toNat + ∑ v : S, (b v).1 + q * (∑ v : S, n v / q) = k * q + r := by
              linarith [hm_eq, hsum_n]
            have := congrArg (· % q) hm'
            simpa [Nat.add_mul_mod_self_left, Nat.mul_mod_left, Nat.mod_eq_of_lt hrq] using this
          have hpb_mem : (p, b) ∈ validPB := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨(LatticePolytope.finite_halfOpenParallelepiped S).mem_toFinset.mpr hp,
                Finset.mem_univ b⟩, hmod, hdiv_all⟩
          have hc_eq : cFun (p, b) + ∑ i : Fin (d + 1), x i = k := by
            dsimp only at hm_eq
            simp only [m] at hm_eq
            have hm' : (p none).toNat + ∑ v : S, (b v).1 + q * (∑ v : S, n v / q) = k * q + r := by
              linarith [hm_eq, hsum_n]
            have hdm := Nat.div_add_mod ((p none).toNat + ∑ v : S, (b v).1) q
            rw [hmod] at hdm
            have hqmul : q * (cFun (p, b) + ∑ v : S, n v / q) = q * k := by
              dsimp only [cFun]; rw [mul_add]; linarith [hdm, hm']
            exact hsum_x.symm ▸ Nat.mul_left_cancel hq hqmul
          ⟨⟨(p, b), hpb_mem⟩, ⟨x, hc_eq⟩⟩
        invFun := fun ⟨⟨⟨p, b⟩, hpb⟩, ⟨x, hxk⟩⟩ ↦
          have hpb0 := Finset.mem_filter.mp hpb
          have hp_mem : p ∈ LatticePolytope.halfOpenParallelepiped S :=
            (LatticePolytope.finite_halfOpenParallelepiped S).mem_toFinset.mp
              (Finset.mem_product.mp hpb0.1).1
          let n : S → ℕ := fun v ↦ q * x (e v) + (b v).1
          have hsum_n : ∑ v : S, n v = q * ∑ i : Fin (d + 1), x i + ∑ v : S, (b v).1 := by
            have hsum_x : ∑ v : S, x (e v) = ∑ i : Fin (d + 1), x i := Equiv.sum_comp e x
            calc
              ∑ v : S, n v = ∑ v : S, (q * x (e v) + (b v).1) := rfl
              _ = (∑ v : S, q * x (e v)) + ∑ v : S, (b v).1 := Finset.sum_add_distrib
              _ = q * (∑ v : S, x (e v)) + ∑ v : S, (b v).1 := by rw [← Finset.mul_sum]
              _ = q * ∑ i : Fin (d + 1), x i + ∑ v : S, (b v).1 := by rw [hsum_x]
          have hm_eq : (p none).toNat + ∑ v : S, n v = m := by
            have hdm := Nat.div_add_mod ((p none).toNat + ∑ v : S, (b v).1) q
            rw [hpb0.2.1] at hdm
            dsimp only [cFun, m] at hxk ⊢
            have hqx : q * (((p none).toNat + ∑ v : S, (b v).1) / q) +
                q * ∑ i : Fin (d + 1), x i = q * k := by
              rw [← mul_add, hxk]
            linarith [hsum_n, hdm, hqx]
          have hdvd : ∀ i : ι, (q : ℤ) ∣ (p (some i) + ∑ v : S, (n v : ℤ) * v.1 i) := fun i ↦ by
            have hrel : p (some i) + ∑ v : S, (n v : ℤ) * v.1 i =
                (p (some i) + ∑ v : S, ((b v).1 : ℤ) * v.1 i) +
                  (q : ℤ) * ∑ v : S, ((x (e v) : ℕ) : ℤ) * v.1 i := by
              have hsplitZ : ∀ v : S, (n v : ℤ) * v.1 i =
                  ((b v).1 : ℤ) * v.1 i + (q : ℤ) * (((x (e v) : ℕ) : ℤ) * v.1 i) := fun v ↦ by
                dsimp only [n]; push_cast; ring
              calc
                p (some i) + ∑ v : S, (n v : ℤ) * v.1 i
                  = p (some i) + ∑ v : S,
                      (((b v).1 : ℤ) * v.1 i + (q : ℤ) * (((x (e v) : ℕ) : ℤ) * v.1 i)) := by
                    congr 1; exact Finset.sum_congr rfl fun v _ ↦ hsplitZ v
                _ = (p (some i) + ∑ v : S, ((b v).1 : ℤ) * v.1 i) +
                      (q : ℤ) * ∑ v : S, ((x (e v) : ℕ) : ℤ) * v.1 i := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc]
            rw [hrel]; exact dvd_add (hpb0.2.2 i) (dvd_mul_right _ _)
          ⟨⟨⟨p, hp_mem⟩, n⟩, hm_eq, hdvd⟩
        left_inv := fun ⟨⟨⟨p, hp⟩, n⟩, _, _⟩ ↦ Subtype.ext (Prod.ext rfl (funext fun v ↦ by
          dsimp only; rw [e.symm_apply_apply]; exact Nat.div_add_mod (n v) q))
        right_inv := fun ⟨⟨⟨p, b⟩, hpb⟩, ⟨x, hxk⟩⟩ ↦ by
          refine Sigma.subtype_ext (Subtype.ext (Prod.ext rfl (funext fun v ↦ Fin.ext ?_)))
            (funext fun i ↦ ?_)
          · dsimp only
            rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (b v).2]
          · dsimp only
            rw [add_comm, Nat.add_mul_div_left _ _ hq,
              Nat.div_eq_of_lt (b (e.symm i)).2, zero_add, e.apply_symm_apply] }
    have hslice_card : ∀ pb : (Option ι → ℤ) × (S → Fin q),
        Nat.card (slice pb) = if cFun pb ≤ k then (k - cFun pb + d).choose d else 0 := fun pb ↦ by
      by_cases hle : cFun pb ≤ k
      · simp only [hle, ↓reduceIte]
        have heq : slice pb ≃ compSlice (d + 1) (k - cFun pb) :=
          { toFun := fun ⟨x, hx⟩ ↦ ⟨x, mem_compSlice.mpr (by omega)⟩
            invFun := fun ⟨x, hx⟩ ↦ ⟨x, by have := mem_compSlice.mp hx; omega⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe,
          card_compSlice_eq_choose (Nat.succ_pos d) (k - cFun pb)]
        simp
      · simp only [hle, ↓reduceIte]
        have : IsEmpty (slice pb) := ⟨fun ⟨_, hx⟩ ↦ hle (by omega)⟩
        exact Nat.card_of_isEmpty
    let instFintypeSlice (pb : (Option ι → ℤ) × (S → Fin q)) : Fintype (slice pb) :=
      if hle : cFun pb ≤ k then
        Fintype.ofEquiv (compSlice (d + 1) (k - cFun pb))
          { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by have := mem_compSlice.mp hx; omega⟩
            invFun := fun ⟨x, hx⟩ ↦ ⟨x, mem_compSlice.mpr (by omega)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      else @Fintype.ofIsEmpty _ ⟨fun ⟨_, hx⟩ ↦ hle (by omega)⟩
    have hfin := LatticePolytope.finite_latticeSet_of_isBounded
      ((LatticePolytope.isCompact_latticePolytope S).smul (q : ℝ)⁻¹).isBounded m
    rw [LatticePolytope.ehrCount_def, hset, ← Nat.card_coe_set_eq]
    change Nat.card ZSet = _
    rw [Nat.card_congr (hZM.trans hMSig), Nat.card_eq_fintype_card, Fintype.card_sigma,
      Finset.sum_coe_sort validPB (fun pb ↦ Fintype.card (slice pb))]
    refine Finset.sum_congr rfl fun pb _ ↦ ?_
    rw [← Nat.card_eq_fintype_card, hslice_card pb]
  refine ⟨∑ pb ∈ validPB, Polynomial.preHilbertPoly ℝ d (cFun pb), ?_, fun k ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun pb _ ↦
      (Polynomial.natDegree_preHilbertPoly ℝ d (cFun pb)).le
  · rw [hcount k, Nat.cast_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun pb hpb ↦ ?_
    have hc_le : cFun pb ≤ k + d := (hcFun_le pb hpb).trans (Nat.le_add_left d k)
    rw [Polynomial.preHilbertPoly_eq_choose_add_sub ℝ d hc_le]
    split_ifs with hle
    · rw [show k + d - cFun pb = k - cFun pb + d by omega]
    · simp [Nat.choose_eq_zero_of_lt (show k + d - cFun pb < d by omega)]

private lemma visibleFaces_cover_and_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P)
    {v₀ : E} [DecidablePred fun G : Set E ↦ v₀ ∉ G]
    (hv₀ : v₀ ∈ P) (hne_sing : ∃ x₁ ∈ P, x₁ ≠ v₀) :
    (hP.nonemptyFacesFinset.filter (fun G ↦ v₀ ∉ G)).Nonempty ∧
      P = ⋃ G ∈ hP.nonemptyFacesFinset.filter (fun G ↦ v₀ ∉ G), convexHull ℝ (insert v₀ G) := by
  let vis := hP.nonemptyFacesFinset.filter (fun G ↦ v₀ ∉ G)
  have hray : ∀ x ∈ P, x ≠ v₀ → ∃ G ∈ vis, x ∈ convexHull ℝ (insert v₀ G) := by
    intro x hx hxne
    have hv_pos : 0 < ‖x - v₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hP.isCompact.isBounded
    let T : Set ℝ := {t : ℝ | 1 ≤ t ∧ v₀ + t • (x - v₀) ∈ P}
    have hTne : T.Nonempty := ⟨1, le_rfl, by simpa using hx⟩
    have hTcl : IsClosed T := isClosed_Ici.inter <|
      hP.isCompact.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hTbdd : BddAbove T := ⟨(R + ‖v₀‖) / ‖x - v₀‖, fun t ⟨ht1, htP⟩ ↦ by
      have hnormP : ‖v₀ + t • (x - v₀)‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hR htP
      have h1 : t * ‖x - v₀‖ = ‖(v₀ + t • (x - v₀)) - v₀‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht1)]
      exact (le_div_iff₀ hv_pos).mpr (by linarith [norm_sub_le (v₀ + t • (x - v₀)) v₀])⟩
    let tStar : ℝ := sSup T
    have ht_mem : tStar ∈ T := hTcl.closure_eq ▸ csSup_mem_closure hTne hTbdd
    have ht_pos : 0 < tStar := zero_lt_one.trans_le ht_mem.1
    let y : E := v₀ + tStar • (x - v₀); let M : Set E := Convex.minimalFace P y
    have hv₀_not_M : v₀ ∉ M := fun hv₀M ↦ by
      obtain ⟨yA, hyA_int, hyA_val⟩ :=
        mem_intrinsicInterior.mp (Convex.mem_intrinsicInterior_minimalFace hP ht_mem.2)
      have hyM : y ∈ M := Convex.mem_minimalFace P y
      have hdir : y - v₀ ∈ (affineSpan ℝ M).direction := by
        simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ M hyM) (subset_affineSpan ℝ M hv₀M)
      let ψ : ℝ → affineSpan ℝ M := fun ε ↦ ⟨y + ε • (y - v₀), by
        rw [add_comm, ← vadd_eq_add]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ε hdir) (subset_affineSpan ℝ M hyM)⟩
      have hψ_cont : Continuous ψ :=
        (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp <| hψ_cont.continuousAt.preimage_mem_nhds
        ((Subtype.ext (by simp [ψ, y, hyA_val]) : ψ 0 = yA) ▸ isOpen_interior.mem_nhds hyA_int)
      let ε : ℝ := δ / 2; have hε_pos : 0 < ε := half_pos hδ_pos
      have hε_ball : ε ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos
      have hyε_P : v₀ + ((1 + ε) * tStar) • (x - v₀) ∈ P := by
        have hsubP := Convex.minimalFace_subset_self ht_mem.2
          (interior_subset (s := Subtype.val ⁻¹' M) (hδ_sub hε_ball))
        have heq : y + ε • (y - v₀) = v₀ + ((1 + ε) * tStar) • (x - v₀) := by
          simp only [y, add_sub_cancel_left, smul_smul, add_mul, one_mul, add_smul, add_assoc]
        rwa [← heq]
      nlinarith [ht_mem.1, le_csSup hTbdd (⟨by nlinarith [ht_mem.1], hyε_P⟩ : (1 + ε) * tStar ∈ T)]
    have hMvis : M ∈ vis := Finset.mem_filter.mpr ⟨hP.mem_nonemptyFacesFinset_iff.mpr
      ⟨Convex.isFace_minimalFace hP ht_mem.2, Convex.minimalFace_nonempty P y⟩, hv₀_not_M⟩
    have hx_combo : x = (1 - tStar⁻¹) • v₀ + tStar⁻¹ • y := by
      simp only [y, smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
      rw [← add_assoc, ← add_smul, sub_add_cancel, one_smul, add_sub_cancel]
    exact ⟨M, hMvis, hx_combo ▸ (convex_convexHull ℝ (insert v₀ M))
      (subset_convexHull ℝ _ (Set.mem_insert v₀ M))
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem v₀ (Convex.mem_minimalFace P y)))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht_mem.1)) (inv_nonneg.mpr ht_pos.le)
      (sub_add_cancel 1 tStar⁻¹)⟩
  rcases hne_sing with ⟨x₁, hx₁P, hx₁ne⟩; obtain ⟨G₁, hG₁vis, -⟩ := hray x₁ hx₁P hx₁ne
  refine ⟨⟨G₁, hG₁vis⟩, Set.Subset.antisymm (fun x hxP ↦ ?_)
    (Set.iUnion₂_subset fun G hGvis ↦ convexHull_min ?_ hP.convex)⟩
  · by_cases hxv : x = v₀
    · rw [hxv]; exact Set.mem_iUnion₂.mpr ⟨G₁, hG₁vis, subset_convexHull ℝ _ (Set.mem_insert _ G₁)⟩
    · obtain ⟨G, hGvis, hxG⟩ := hray x hxP hxv; exact Set.mem_iUnion₂.mpr ⟨G, hGvis, hxG⟩
  · have hGface := (hP.mem_nonemptyFacesFinset_iff.mp (Finset.mem_filter.mp hGvis).1).1
    exact Set.insert_subset hv₀ (Convex.isFace_iff.mp hGface).subset

private lemma pyramid_param_le_of_isFace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P F : Set E} (hF : Convex.IsFace P F) (hFne : F.Nonempty)
    {v₀ : E} (hv₀P : v₀ ∈ P) (hv₀F : v₀ ∉ F) {t₁ t₂ : ℝ} (ht₂ : t₂ ≤ 1) {q₁ q₂ : E}
    (hq₁ : q₁ ∈ F) (hq₂ : q₂ ∈ P) (heq : (1 - t₁) • q₁ + t₁ • v₀ = (1 - t₂) • q₂ + t₂ • v₀) :
    t₂ ≤ t₁ := by
  obtain ⟨l, hl⟩ := (Convex.isFace_iff.mp hF) hFne
  have hq₁_mem : q₁ ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := hl ▸ hq₁
  have hlv₀_lt : l v₀ < l q₁ := lt_of_le_of_ne (hq₁_mem.2 v₀ hv₀P) fun hv ↦
    hv₀F (hl ▸ ⟨hv₀P, fun y hy ↦ (hq₁_mem.2 y hy).trans hv.symm.le⟩)
  have hl_eq : (1 - t₁) * l q₁ + t₁ * l v₀ = (1 - t₂) * l q₂ + t₂ * l v₀ := by
    simpa only [map_add, map_smul, smul_eq_mul] using congrArg l heq
  nlinarith [mul_le_mul_of_nonneg_left (hq₁_mem.2 q₂ hq₂) (sub_nonneg.mpr ht₂)]

private lemma convexHull_insert_inter_convexHull_insert {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P F₁ F₂ : Set E} (hP : Convex ℝ P) (hF₁ : Convex.IsFace P F₁)
    (hF₂ : Convex.IsFace P F₂) {v₀ : E} (hv₀P : v₀ ∈ P) (hv₀₁ : v₀ ∉ F₁) (hv₀₂ : v₀ ∉ F₂) :
    convexHull ℝ (insert v₀ F₁) ∩ convexHull ℝ (insert v₀ F₂) =
      convexHull ℝ (insert v₀ (F₁ ∩ F₂)) := by
  refine Set.Subset.antisymm ?_ fun x hx ↦
    ⟨convexHull_mono (Set.insert_subset_insert Set.inter_subset_left) hx,
     convexHull_mono (Set.insert_subset_insert Set.inter_subset_right) hx⟩
  rcases F₁.eq_empty_or_nonempty with rfl | hF₁ne; · simp
  rcases F₂.eq_empty_or_nonempty with rfl | hF₂ne; · simp
  rintro x ⟨hx₁, hx₂⟩
  have hF₁exp := Convex.isFace_iff.mp hF₁; have hF₂exp := Convex.isFace_iff.mp hF₂
  rw [← Convex.pyramid_def, Convex.mem_pyramid_iff (hF₁exp.convex hP) hF₁ne] at hx₁
  rw [← Convex.pyramid_def, Convex.mem_pyramid_iff (hF₂exp.convex hP) hF₂ne] at hx₂
  rcases hx₁ with ⟨t₁, ht₁, q₁, hq₁, rfl⟩; rcases hx₂ with ⟨t₂, ht₂, q₂, hq₂, heq⟩
  have ht_eq : t₁ = t₂ := le_antisymm
    (pyramid_param_le_of_isFace hF₂ hF₂ne hv₀P hv₀₂ ht₁.2 hq₂ (hF₁exp.subset hq₁) heq.symm)
    (pyramid_param_le_of_isFace hF₁ hF₁ne hv₀P hv₀₁ ht₂.2 hq₁ (hF₂exp.subset hq₂) heq)
  subst ht_eq
  by_cases ht1 : t₁ = 1
  · subst ht1; simpa using subset_convexHull ℝ (insert v₀ (F₁ ∩ F₂)) (Set.mem_insert v₀ _)
  · have hq_eq : q₁ = q₂ := by
      simpa [inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm ht1))] using
        congrArg ((1 - t₁)⁻¹ • ·) (add_right_cancel heq)
    subst hq_eq
    exact (convex_convexHull ℝ (insert v₀ (F₁ ∩ F₂)))
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem v₀ ⟨hq₁, hq₂⟩))
      (subset_convexHull ℝ _ (Set.mem_insert v₀ _))
      (sub_nonneg.mpr ht₁.2) ht₁.1 (sub_add_cancel 1 t₁)

private lemma isFace_biInter {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P : Set E} {J : Finset (Set E)} (hJne : J.Nonempty)
    (hJface : ∀ G ∈ J, Convex.IsFace P G) : Convex.IsFace P (⋂ G ∈ J, G) := by
  induction hJne using Finset.Nonempty.cons_induction with
  | singleton G => simpa using hJface G (Finset.mem_singleton_self G)
  | cons G J' hnotmem _ ih =>
    change Convex.IsFace P (⋂ H ∈ (J'.cons G hnotmem : Set (Set E)), H)
    rw [Finset.coe_cons, Set.biInter_insert]
    exact (hJface G (Finset.mem_cons_self G J')).inter
      (ih fun H hH ↦ hJface H (Finset.mem_cons_of_mem hH))

private lemma biInter_convexHull_insert {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P : Set E} (hP : Convex ℝ P) {v₀ : E} (hv₀P : v₀ ∈ P)
    {J : Finset (Set E)} (hJne : J.Nonempty) (hJ : ∀ G ∈ J, Convex.IsFace P G ∧ v₀ ∉ G) :
    (⋂ G ∈ J, convexHull ℝ (insert v₀ G)) = convexHull ℝ (insert v₀ (⋂ G ∈ J, G)) := by
  induction hJne using Finset.Nonempty.cons_induction with
  | singleton G => simp
  | cons G J' hnotmem hJ'ne ih =>
    have hG := hJ G (Finset.mem_cons_self G J')
    have hJ' : ∀ H ∈ J', Convex.IsFace P H ∧ v₀ ∉ H :=
      fun H hH ↦ hJ H (Finset.mem_cons_of_mem hH)
    have hface' := isFace_biInter hJ'ne fun H hH ↦ (hJ' H hH).1
    have hv₀_not' : v₀ ∉ ⋂ H ∈ J', H :=
      let ⟨H₀, hH₀⟩ := hJ'ne; fun hmem ↦ (hJ' H₀ hH₀).2 (Set.mem_iInter₂.mp hmem H₀ hH₀)
    change (⋂ H ∈ (J'.cons G hnotmem : Set (Set E)), convexHull ℝ (insert v₀ H)) =
      convexHull ℝ (insert v₀ (⋂ H ∈ (J'.cons G hnotmem : Set (Set E)), H))
    rw [Finset.coe_cons, Set.biInter_insert, Set.biInter_insert]
    change convexHull ℝ (insert v₀ G) ∩ (⋂ H ∈ J', convexHull ℝ (insert v₀ H)) =
      convexHull ℝ (insert v₀ (G ∩ ⋂ H ∈ J', H))
    rw [ih hJ', convexHull_insert_inter_convexHull_insert hP hG.1 hface' hv₀P hG.2 hv₀_not']

private lemma isFace_latticePolytope_eq_filter {ι : Type*} [Finite ι]
    {S : Finset (ι → ℤ)} {F : Set (ι → ℝ)}
    [DecidablePred fun z : ι → ℤ ↦ LatticePolytope.intCast z ∈ F]
    (hF : Convex.IsFace (LatticePolytope.latticePolytope S) F) :
    F = LatticePolytope.latticePolytope (S.filter fun z ↦ LatticePolytope.intCast z ∈ F) := by
  have := Fintype.ofFinite ι
  have hFeq :=
    Convex.IsFace.eq_convexHull_extremePoints (LatticePolytope.isPolytope_latticePolytope S) hF
  refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
  · rw [hFeq] at hx; revert x; rw [LatticePolytope.latticePolytope_def]
    refine convexHull_mono fun x ⟨hx_ext, hxF⟩ ↦ ?_
    obtain ⟨z, hzS, rfl⟩ := extremePoints_convexHull_subset hx_ext
    exact ⟨z, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hzS, hxF⟩), rfl⟩
  · rw [LatticePolytope.latticePolytope_def]
    refine convexHull_min (fun x hx ↦ ?_)
      ((Convex.isFace_iff.mp hF).convex (LatticePolytope.convex_latticePolytope S))
    rcases hx with ⟨z, hzT, rfl⟩; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hzT)).2

private lemma convexHull_insert_latticePolytope {ι : Type*} [DecidableEq (ι → ℤ)]
    (z₀ : ι → ℤ) (T : Finset (ι → ℤ)) :
    convexHull ℝ (insert (LatticePolytope.intCast z₀) (LatticePolytope.latticePolytope T)) =
      LatticePolytope.latticePolytope (insert z₀ T) := by
  rw [LatticePolytope.latticePolytope_def, LatticePolytope.latticePolytope_def,
    Finset.coe_insert, Set.image_insert_eq]
  exact Set.Subset.antisymm
    (convexHull_min (Set.insert_subset (subset_convexHull ℝ _ (Set.mem_insert _ _))
      (convexHull_mono (Set.subset_insert _ _))) (convex_convexHull ℝ _))
    (convexHull_mono (Set.insert_subset_insert (subset_convexHull ℝ _)))

private lemma exists_proper_affineBasis_subset {ι : Type*}
    {S : Finset (ι → ℤ)}
    (hNotAff : ¬ AffineIndependent ℝ (fun v : S ↦ LatticePolytope.intCast v.1)) :
    ∃ (B : Finset (ι → ℤ)) (z₀ : ι → ℤ), B ⊆ S ∧ B.Nonempty ∧ z₀ ∈ S ∧ z₀ ∉ B ∧
      LatticePolytope.affineDim (LatticePolytope.latticePolytope B) =
        LatticePolytope.affineDim (LatticePolytope.latticePolytope S) := by
  classical
  rw [affineIndependent_iff] at hNotAff; push Not at hNotAff
  obtain ⟨s, w, hw_sum, hw_vec, v₀, hv₀s, hw₀⟩ := hNotAff
  have hadd_sum := Finset.add_sum_erase s w hv₀s
  have hadd_vec := Finset.add_sum_erase s
    (fun e : S ↦ w e • LatticePolytope.intCast e.1) hv₀s
  rw [hw_sum] at hadd_sum; rw [hw_vec] at hadd_vec
  have herase_ne : (s.erase v₀).Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [he, Finset.sum_empty, add_zero] at hadd_sum; exact hw₀ hadd_sum
  rcases herase_ne with ⟨v₁, hv₁⟩; let z₀ : ι → ℤ := v₀.1; let B : Finset (ι → ℤ) := S.erase z₀
  have memB_of_erase : ∀ e ∈ s.erase v₀, e.1 ∈ B := fun e he ↦
    Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp he).1 (Subtype.ext h), e.2⟩
  have hv₁B : LatticePolytope.intCast v₁.1 ∈
      LatticePolytope.intCast '' (B : Set (ι → ℤ)) :=
    ⟨v₁.1, memB_of_erase v₁ hv₁, rfl⟩
  let u : S → ℝ := fun e ↦ -(w e / w v₀)
  have hu_sum : ∑ e ∈ s.erase v₀, u e = 1 := by
    simp only [u, div_eq_mul_inv, ← neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
    rw [eq_neg_of_add_eq_zero_right hadd_sum, neg_neg, mul_inv_cancel₀ hw₀]
  have hu_vec : ∑ e ∈ s.erase v₀, u e • LatticePolytope.intCast e.1 =
      LatticePolytope.intCast z₀ := by
    have hvec_eq := eq_neg_of_add_eq_zero_right hadd_vec; funext i; have hi := congrFun hvec_eq i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, u] at hi ⊢
    have hmul : ∑ x ∈ s.erase v₀, -(w x / w v₀) * LatticePolytope.intCast x.1 i =
        -(w v₀)⁻¹ * ∑ x ∈ s.erase v₀, w x * LatticePolytope.intCast x.1 i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hmul, hi]; field_simp [hw₀]; rfl
  have hz₀_vsub : LatticePolytope.intCast z₀ - LatticePolytope.intCast v₁.1 ∈
      vectorSpan ℝ (LatticePolytope.intCast '' (B : Set (ι → ℤ))) := by
    have heq : LatticePolytope.intCast z₀ - LatticePolytope.intCast v₁.1 =
        ∑ e ∈ s.erase v₀, u e • (LatticePolytope.intCast e.1 -ᵥ LatticePolytope.intCast v₁.1) := by
      simp only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hu_vec, hu_sum, one_smul]
    rw [heq]; exact Submodule.sum_mem _ fun e he ↦ Submodule.smul_mem _ _
      (vsub_mem_vectorSpan ℝ ⟨e.1, memB_of_erase e he, rfl⟩ hv₁B)
  have hmem_vsub : ∀ z ∈ S, LatticePolytope.intCast z - LatticePolytope.intCast v₁.1 ∈
      vectorSpan ℝ (LatticePolytope.intCast '' (B : Set (ι → ℤ))) := fun z hzS ↦
    if hz : z = z₀ then hz ▸ hz₀_vsub
    else vsub_mem_vectorSpan ℝ ⟨z, Finset.mem_erase.mpr ⟨hz, hzS⟩, rfl⟩ hv₁B
  have hspan_eq : vectorSpan ℝ (LatticePolytope.intCast '' (B : Set (ι → ℤ))) =
      vectorSpan ℝ (LatticePolytope.intCast '' (S : Set (ι → ℤ))) := by
    refine le_antisymm
      (vectorSpan_mono ℝ (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset z₀ S)))) ?_
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨z₁, hz₁S, rfl⟩, _, ⟨z₂, hz₂S, rfl⟩, rfl⟩
    dsimp only; rw [SetLike.mem_coe, show LatticePolytope.intCast z₁ -ᵥ
        LatticePolytope.intCast z₂ =
      (LatticePolytope.intCast z₁ - LatticePolytope.intCast v₁.1) -
        (LatticePolytope.intCast z₂ - LatticePolytope.intCast v₁.1) by simp [vsub_eq_sub]]
    exact Submodule.sub_mem _ (hmem_vsub z₁ hz₁S) (hmem_vsub z₂ hz₂S)
  refine ⟨B, z₀, Finset.erase_subset z₀ S, ⟨v₁.1, memB_of_erase v₁ hv₁⟩, v₀.2,
    Finset.notMem_erase z₀ S, ?_⟩
  rw [LatticePolytope.affineDim_def, LatticePolytope.affineDim_def,
    LatticePolytope.vectorSpan_latticePolytope, LatticePolytope.vectorSpan_latticePolytope,
    hspan_eq]

private lemma rational_latticePolytope_residue_poly {ι : Type*} [Finite ι] {S : Finset (ι → ℤ)}
    (hS : S.Nonempty) {q r : ℕ} (hr0 : 0 < r) (hrq : r < q) :
    ∃ p : ℝ[X], p.natDegree ≤ LatticePolytope.affineDim (LatticePolytope.latticePolytope S) ∧
      ∀ k : ℕ,
        (LatticePolytope.ehrCount ((q : ℝ)⁻¹ • LatticePolytope.latticePolytope S) (k * q + r) :
            ℝ) =
          p.eval (k : ℝ) := by
  classical
  have := Fintype.ofFinite ι
  have hq : 0 < q := hr0.trans hrq
  suffices ∀ (cardN : ℕ) (S : Finset (ι → ℤ)), S.card = cardN → S.Nonempty →
      ∃ p : ℝ[X], p.natDegree ≤ LatticePolytope.affineDim (LatticePolytope.latticePolytope S) ∧
        ∀ k : ℕ,
          (LatticePolytope.ehrCount ((q : ℝ)⁻¹ • LatticePolytope.latticePolytope S) (k * q + r) :
              ℝ) =
            p.eval (k : ℝ) from this S.card S rfl hS
  intro cardN
  induction cardN using Nat.strong_induction_on with
  | ind cardN ih =>
    intro S hcard hS
    by_cases hAff : AffineIndependent ℝ (fun v : S ↦ LatticePolytope.intCast v.1)
    · exact rational_simplex_residue_poly hS hAff hr0 hrq
    · obtain ⟨B, z₀, hBsub, hBne, hz₀S, hz₀B, hdimBP⟩ := exists_proper_affineBasis_subset hAff
      let v₀ : ι → ℝ := LatticePolytope.intCast z₀
      let P : Set (ι → ℝ) := LatticePolytope.latticePolytope S
      have hP : Convex.IsPolytope P := LatticePolytope.isPolytope_latticePolytope S
      have hv₀P : v₀ ∈ P := LatticePolytope.intCast_mem_latticePolytope hz₀S
      have hne_sing : ∃ x₁ ∈ P, x₁ ≠ v₀ :=
        let ⟨b₀, hb₀B⟩ := hBne
        ⟨LatticePolytope.intCast b₀, LatticePolytope.intCast_mem_latticePolytope (hBsub hb₀B),
          fun heq ↦ hz₀B (LatticePolytope.intCast_injective heq ▸ hb₀B)⟩
      let vis := hP.nonemptyFacesFinset.filter (fun G ↦ v₀ ∉ G)
      obtain ⟨_, hPcover⟩ := visibleFaces_cover_and_nonempty hP hv₀P hne_sing
      let SJ : Finset (Set (ι → ℝ)) → Finset (ι → ℤ) :=
        fun J ↦ insert z₀ (S.filter fun z ↦ LatticePolytope.intCast z ∈ ⋂ G ∈ J, G)
      have hSJ_props : ∀ J : Finset (Set (ι → ℝ)), J ⊆ vis → J.Nonempty →
          (⋂ G ∈ J, convexHull ℝ (insert v₀ G)) = LatticePolytope.latticePolytope (SJ J) ∧
            (SJ J).Nonempty ∧ (SJ J).card < cardN ∧ SJ J ⊆ S := by
        intro J hJvis hJne
        have hJ_face_not : ∀ G ∈ J, Convex.IsFace P G ∧ v₀ ∉ G := fun G hGJ ↦
          ⟨(hP.mem_nonemptyFacesFinset_iff.mp (Finset.mem_filter.mp (hJvis hGJ)).1).1,
           (Finset.mem_filter.mp (hJvis hGJ)).2⟩
        have hGJ_eq := isFace_latticePolytope_eq_filter
          (isFace_biInter hJne fun G hGJ ↦ (hJ_face_not G hGJ).1)
        have hInter_eq :
            (⋂ G ∈ J, convexHull ℝ (insert v₀ G)) = LatticePolytope.latticePolytope (SJ J) := by
          rw [biInter_convexHull_insert (LatticePolytope.convex_latticePolytope S)
              hv₀P hJne hJ_face_not,
            hGJ_eq, convexHull_insert_latticePolytope]
        have hSJ_sub : SJ J ⊆ S := Finset.insert_subset hz₀S (Finset.filter_subset _ S)
        have hB_not_sub : ¬ B ⊆ S.filter fun z ↦
            LatticePolytope.intCast z ∈ ⋂ G ∈ J, G := fun hsub ↦ by
          rcases hJne with ⟨G₀, hG₀J⟩; have hG₀vis := hJvis hG₀J
          have hG₀_info := hP.mem_nonemptyFacesFinset_iff.mp (Finset.mem_filter.mp hG₀vis).1
          have hdim_lt := Convex.affineDim_lt_of_isFace_ne
            (LatticePolytope.convex_latticePolytope S)
            hG₀_info.1 hG₀_info.2 (fun heq ↦ (Finset.mem_filter.mp hG₀vis).2 (heq ▸ hv₀P))
          have hdim_le := Convex.affineDim_mono ((LatticePolytope.latticePolytope_mono hsub).trans
            (hGJ_eq.symm.subset.trans fun x hx ↦ Set.mem_iInter₂.mp hx G₀ hG₀J))
          rw [Convex.affineDim_def, ← LatticePolytope.affineDim_def, hdimBP,
            LatticePolytope.affineDim_def, ← Convex.affineDim_def] at hdim_le
          omega
        obtain ⟨b, hbB, hb_not⟩ := Finset.not_subset.mp hB_not_sub
        have hb_not_SJ : b ∉ SJ J := fun hm ↦
          (Finset.mem_insert.mp hm).elim (fun heq ↦ hz₀B (heq ▸ hbB)) hb_not
        exact ⟨hInter_eq, Finset.insert_nonempty _ _,
          hcard ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hSJ_sub, fun heq ↦ hb_not_SJ (heq ▸ hBsub hbB)⟩), hSJ_sub⟩
      let idx := vis.powerset.filter (·.Nonempty)
      have hIH_poly : ∀ t : idx,
          ∃ p : ℝ[X], p.natDegree ≤ LatticePolytope.affineDim P ∧
            ∀ k : ℕ, (LatticePolytope.ehrCount
              ((q : ℝ)⁻¹ • LatticePolytope.latticePolytope (SJ t.1)) (k * q + r) : ℝ) =
              p.eval (k : ℝ) := fun t ↦ by
        obtain ⟨-, hne_t, hlt_t, hsub_t⟩ := hSJ_props t.1
          (Finset.mem_powerset.mp (Finset.mem_filter.mp t.2).1) (Finset.mem_filter.mp t.2).2
        obtain ⟨p, hpdeg, hpeval⟩ := ih (SJ t.1).card hlt_t (SJ t.1) rfl hne_t
        have hdim_mono : LatticePolytope.affineDim (LatticePolytope.latticePolytope (SJ t.1)) ≤
            LatticePolytope.affineDim P := by
          rw [LatticePolytope.affineDim_def, LatticePolytope.affineDim_def]
          exact Submodule.finrank_mono
            (vectorSpan_mono ℝ (LatticePolytope.latticePolytope_mono hsub_t))
        exact ⟨p, hpdeg.trans hdim_mono, hpeval⟩
      choose p_t hp_deg hp_eval using hIH_poly
      refine ⟨∑ t : idx, Polynomial.C ((-1 : ℝ) ^ (t.1.card + 1)) * p_t t,
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans (hp_deg t), fun k ↦ ?_⟩
      let m : ℕ := k * q + r
      have hm : 0 < m := Nat.add_pos_right _ hr0
      have hfinP := LatticePolytope.finite_latticeSet_of_isBounded
        ((LatticePolytope.isCompact_latticePolytope S).smul (q : ℝ)⁻¹).isBounded m
      let LP : Finset (ι → ℤ) := hfinP.toFinset
      let LG : Set (ι → ℝ) → Finset (ι → ℤ) := fun G ↦
        LP.filter fun z ↦ z ∈ LatticePolytope.latticeSet ((q : ℝ)⁻¹ • convexHull ℝ (insert v₀ G)) m
      have hbiU : vis.biUnion LG = LP := by
        ext z; simp only [Finset.mem_biUnion, LG, Finset.mem_filter]
        refine ⟨fun ⟨_, _, hzP, _⟩ ↦ hzP, fun hzP ↦ ?_⟩
        rw [hfinP.mem_toFinset, rational_latticeSet_eq hq hm] at hzP
        rcases LatticePolytope.mem_latticeSet.mp hzP with ⟨x, hxP, hmx⟩
        have hxP' : x ∈ P := hxP
        change x ∈ P at hxP; rw [hPcover, Set.mem_iUnion₂] at hxP
        rcases hxP with ⟨G, hGvis, hxG⟩
        refine ⟨G, hGvis, hfinP.mem_toFinset.mpr ?_, ?_⟩
        · rw [rational_latticeSet_eq hq hm]; exact ⟨x, hxP', hmx⟩
        · rw [rational_latticeSet_eq hq hm]; exact ⟨x, hxG, hmx⟩
      have hinf_card : ∀ t : idx,
          (t.1.inf' (Finset.mem_filter.mp t.2).2 LG).card =
            LatticePolytope.ehrCount ((q : ℝ)⁻¹ • LatticePolytope.latticePolytope (SJ t.1)) m :=
        fun t ↦ by
          have ht_vis := Finset.mem_powerset.mp (Finset.mem_filter.mp t.2).1
          have ht_ne := (Finset.mem_filter.mp t.2).2
          obtain ⟨hInter_eq, -, -, hSJ_sub⟩ := hSJ_props t.1 ht_vis ht_ne
          have hfin_t := LatticePolytope.finite_latticeSet_of_isBounded
            ((LatticePolytope.isCompact_latticePolytope (SJ t.1)).smul (q : ℝ)⁻¹).isBounded m
          have hlat_inter :
              (⋂ G ∈ t.1,
                  LatticePolytope.latticeSet ((q : ℝ)⁻¹ • convexHull ℝ (insert v₀ G)) m) =
                LatticePolytope.latticeSet
                  ((q : ℝ)⁻¹ • LatticePolytope.latticePolytope (SJ t.1)) m := by
            ext z; simp only [Set.mem_iInter, rational_latticeSet_eq hq hm, Set.mem_ofPred_eq,
              LatticePolytope.mem_latticeSet, Set.mem_smul_set]
            constructor
            · intro hz
              rcases ht_ne with ⟨G₀, hG₀⟩
              obtain ⟨x, _, hmx⟩ := hz G₀ hG₀
              refine ⟨x, ?_, hmx⟩
              rw [← hInter_eq, Set.mem_iInter₂]
              intro G hG
              obtain ⟨y, hyG, hmy⟩ := hz G hG
              have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
              have hxy : y = x := by
                have hsm : (m : ℝ) • y = (m : ℝ) • x := hmy.trans hmx.symm
                exact smul_right_injective (ι → ℝ) hm0 hsm
              exact hxy ▸ hyG
            · rintro ⟨x, hx, hmx⟩ G hG
              rw [← hInter_eq, Set.mem_iInter₂] at hx
              exact ⟨x, hx G hG, hmx⟩
          have hset_eq : t.1.inf' ht_ne LG = hfin_t.toFinset := by
            ext z; rw [Finset.mem_inf', Set.Finite.mem_toFinset]
            refine ⟨fun hall ↦ ?_, fun hz_t G hGt ↦ Finset.mem_filter.mpr ⟨hfinP.mem_toFinset.mpr
              (Set.smul_set_mono
                (Set.smul_set_mono (LatticePolytope.latticePolytope_mono hSJ_sub)) hz_t), ?_⟩⟩
            · rw [← hlat_inter, Set.mem_iInter₂]
              exact fun G hGt ↦ (Finset.mem_filter.mp (hall G hGt)).2
            · rw [← hlat_inter, Set.mem_iInter₂] at hz_t; exact hz_t G hGt
          rw [hset_eq, LatticePolytope.ehrCount_def, Set.ncard_eq_toFinset_card _ hfin_t]
      have hie := congrArg (Int.cast (R := ℝ)) (Finset.inclusion_exclusion_card_biUnion vis LG)
      rw [hbiU, (Set.ncard_eq_toFinset_card _ hfinP).symm, ← LatticePolytope.ehrCount_def,
        Int.cast_natCast, Int.cast_sum] at hie
      rw [hie, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hinf_card t, Polynomial.eval_mul, Polynomial.eval_C, ← hp_eval t k]; push_cast; rfl

private lemma tendsto_eval_div_pow_subseq {n q r : ℕ} (hq : 0 < q) {p : ℝ[X]}
    (hp : p.natDegree ≤ n) :
    Filter.Tendsto (fun k : ℕ ↦ p.eval ((k * q + r : ℕ) : ℝ) / ((k * q + r : ℕ) : ℝ) ^ n)
      Filter.atTop (nhds (p.coeff n)) := by
  have hseq : Filter.Tendsto (fun k : ℕ ↦ k * q + r) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun k hk ↦ ?_⟩
    have h1 : b ≤ k * 1 := by simpa using hk
    have h2 : k * 1 ≤ k * q := Nat.mul_le_mul_left k hq
    omega
  have hbase : Filter.Tendsto (fun S : ℕ ↦ p.eval (S : ℝ) / (S : ℝ) ^ n)
      Filter.atTop (nhds (p.coeff n)) := by
    have hpoly : p = ∑ j ∈ Finset.range (n + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ j := by
      ext k; rw [Polynomial.finsetSum_coeff]
      by_cases hk : k < n + 1
      · rw [Finset.sum_eq_single k (fun _ _ hjk ↦ by simp [hjk.symm])
          (fun hm ↦ absurd (Finset.mem_range.mpr hk) hm)]; simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))]
        exact (Finset.sum_eq_zero fun j hj ↦ by
          have := Finset.mem_range.mp hj; simp [show k ≠ j by omega]).symm
    have hsum : Filter.Tendsto
        (fun S : ℕ ↦ ∑ j ∈ Finset.range (n + 1), p.coeff j * ((S : ℝ) ^ j / (S : ℝ) ^ n))
        Filter.atTop (nhds (∑ j ∈ Finset.range (n + 1), if j = n then p.coeff n else 0)) := by
      refine tendsto_finsetSum (Finset.range (n + 1)) fun j hj ↦ ?_
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rcases eq_or_lt_of_le hj' with rfl | hjlt
      · simp only [↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with S hS
        rw [div_self (pow_ne_zero j (Nat.cast_ne_zero.mpr hS.ne')), mul_one]
      · simp only [hjlt.ne, ↓reduceIte]
        have htend : Filter.Tendsto (fun S : ℕ ↦ p.coeff j * ((S : ℝ) ^ (n - j))⁻¹)
            Filter.atTop (nhds (p.coeff j * 0)) :=
          tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
            ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hjlt)).comp tendsto_natCast_atTop_atTop))
        rw [mul_zero] at htend
        refine htend.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with S hS
        have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
        have hexp : (S : ℝ) ^ n = (S : ℝ) ^ j * (S : ℝ) ^ (n - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hjlt.le]
        rw [hexp]; field_simp [pow_ne_zero j hS0, pow_ne_zero (n - j) hS0]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ↓reduceIte] at hsum
    refine hsum.congr fun S ↦ ?_
    conv_rhs => rw [hpoly]
    rw [Polynomial.eval_finsetSum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_div_assoc]
  exact hbase.comp hseq

/-- **Full Multi-Residue Rational Ehrhart Quasi-Polynomiality**: if `q > 0` and `(q : ℝ) • P` equals
a nonempty lattice polytope `latticePolytope Vtx` in `Fin n → ℝ`, then for **every** residue class
`r : Fin q` there exists a polynomial `P_r : ℝ[X]` of degree at most `affineDim P` matching
`ehrCount P (k * q + r.1)` for all `k : ℕ`, with `X^n`-coefficient `volume.real P` when `P` is
full-dimensional. -/
theorem ehrhart_rationalPolytope_quasiPoly {n q : ℕ} (hq : 0 < q) (P : Set (Fin n → ℝ))
    {Vtx : Finset (Fin n → ℤ)} (hVtx : Vtx.Nonempty)
    (hscale : (q : ℝ) • P = LatticePolytope.latticePolytope Vtx) (r : Fin q) :
    ∃ P_r : ℝ[X], P_r.natDegree ≤ LatticePolytope.affineDim P ∧
      (∀ k : ℕ, (LatticePolytope.ehrCount P (k * q + r.1) : ℝ) =
        P_r.eval ((k * q + r.1 : ℕ) : ℝ)) ∧
      (LatticePolytope.affineDim P = n →
        P_r.coeff n = MeasureTheory.Measure.real MeasureTheory.volume P) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hPeq : P = (q : ℝ)⁻¹ • LatticePolytope.latticePolytope Vtx := by
    rw [← hscale, inv_smul_smul₀ hq0]
  have hdim_eq : LatticePolytope.affineDim P =
      LatticePolytope.affineDim (LatticePolytope.latticePolytope Vtx) := by
    rw [← hscale, LatticePolytope.affineDim_smul P hq]
  have hres : ∃ p0 : ℝ[X], p0.natDegree ≤ LatticePolytope.affineDim P ∧
      ∀ k : ℕ, (LatticePolytope.ehrCount P (k * q + r.1) : ℝ) = p0.eval (k : ℝ) := by
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · obtain ⟨p0, hp0deg, hp0eval⟩ := ehrhart_latticePolytope_poly hVtx
      refine ⟨p0, hdim_eq.symm ▸ hp0deg, fun k ↦ ?_⟩
      rw [hr0, add_zero, mul_comm k q, ← LatticePolytope.ehrCount_smul P q k, hscale, hp0eval k]
    · obtain ⟨p0, hp0deg, hp0eval⟩ := rational_latticePolytope_residue_poly hVtx hrpos r.2
      exact ⟨p0, hdim_eq.symm ▸ hp0deg, fun k ↦ hPeq ▸ hp0eval k⟩
  rcases hres with ⟨p0, hp0deg, hp0eval⟩
  let P_r : ℝ[X] := p0.comp (Polynomial.C (q : ℝ)⁻¹ * (Polynomial.X - Polynomial.C (r.1 : ℝ)))
  have hdeg : P_r.natDegree ≤ LatticePolytope.affineDim P := by
    have hlin : (Polynomial.C (q : ℝ)⁻¹ * (Polynomial.X - Polynomial.C (r.1 : ℝ))).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_sub_C.trans_le Polynomial.natDegree_X_le)
    exact Polynomial.natDegree_comp_le.trans (by nlinarith)
  have heval : ∀ k : ℕ, (LatticePolytope.ehrCount P (k * q + r.1) : ℝ) =
      P_r.eval ((k * q + r.1 : ℕ) : ℝ) := fun k ↦ by
    rw [hp0eval k]
    simp only [P_r, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add, Nat.cast_mul, add_sub_cancel_right]
    rw [mul_left_comm, inv_mul_cancel₀ hq0, mul_one]
  refine ⟨P_r, hdeg, heval, fun hdim ↦ ?_⟩
  rw [hdim] at hdeg
  have hP_comp : IsCompact P := by
    rw [hPeq]
    exact (LatticePolytope.isCompact_latticePolytope Vtx).smul (q : ℝ)⁻¹
  have hP_conv : Convex ℝ P := by
    rw [hPeq]
    exact (LatticePolytope.convex_latticePolytope Vtx).smul (q : ℝ)⁻¹
  have hseq : Filter.Tendsto (fun k : ℕ ↦ k * q + r.1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun k hk ↦ ?_⟩
    have h1 : b ≤ k * 1 := by simpa using hk
    have h2 : k * 1 ≤ k * q := Nat.mul_le_mul_left k hq
    omega
  have hlim1 : Filter.Tendsto
      (fun k : ℕ ↦ (LatticePolytope.ehrCount P (k * q + r.1) : ℝ) / ((k * q + r.1 : ℕ) : ℝ) ^ n)
      Filter.atTop (nhds (MeasureTheory.Measure.real MeasureTheory.volume P)) := by
    have hbase := LatticePolytope.tendsto_ehrCount_div_pow_volume hP_comp hP_conv
    simp only [Fintype.card_fin] at hbase
    exact hbase.comp hseq
  have hlim2 : Filter.Tendsto
      (fun k : ℕ ↦ (LatticePolytope.ehrCount P (k * q + r.1) : ℝ) / ((k * q + r.1 : ℕ) : ℝ) ^ n)
      Filter.atTop (nhds (P_r.coeff n)) :=
    (tendsto_eval_div_pow_subseq hq hdeg).congr fun k ↦ by rw [heval k]
  exact tendsto_nhds_unique hlim2 hlim1

end RationalEhrhartQuasiPoly

/-! ### Section 2: Rational Vertex Representation and Affine Dimension of `projectedConeSimplex` -/

section ProjectedConeRationality

/-- Affine dimension of `projectedConeSimplex V` is full (`= n`) whenever `V` possesses an
efficient building block (`linearCoeff V j₀ < 0`). -/
theorem affineDim_projectedConeSimplex {p n : ℕ} (V : ValenceSchema p (n + 1))
    {j₀ : Fin (n + 1)} (heff : IsEfficientBlock V j₀) :
    LatticePolytope.affineDim (projectedConeSimplex V) = n := by
  simpa only [Fintype.card_fin] using LatticePolytope.affineDim_eq_card_of_nonempty_interior
    (interior_projectedConeSimplex_nonempty V heff)

/-- Rational vertex of the projected standard `n`-simplex corresponding to block `j : Fin (n + 1)`.
-/
def coneProjVertex {n : ℕ} (j : Fin (n + 1)) : Fin n → ℚ :=
  Fin.cases 0 (fun i ↦ Pi.single i (1 : ℚ)) j

/-- Edge-cut rational vertex where `∑ c_k x_k = 0` intersects the edge `[e_i, e_j]` for an
efficient block `i` (`c_i < 0`) and a zombie generator `j` (`c_j > 0`). -/
def coneEdgeVertex {p n : ℕ} (V : ValenceSchema p (n + 1)) (i j : Fin (n + 1)) : Fin n → ℚ :=
  let ci := linearCoeffRat V i
  let cj := linearCoeffRat V j
  (cj / (cj - ci)) • coneProjVertex i + (-ci / (cj - ci)) • coneProjVertex j

/-- Finite set of all rational extreme-point generators of `projectedConeSimplex V`. -/
def coneRatVerts {p n : ℕ} (V : ValenceSchema p (n + 1)) : Finset (Fin n → ℚ) :=
  ((Finset.univ.filter fun i : Fin (n + 1) ↦ linearCoeffRat V i ≤ 0).image coneProjVertex) ∪
    (((Finset.univ : Finset (Fin (n + 1))) ×ˢ Finset.univ).filter
      (fun ij ↦ linearCoeffRat V ij.1 < 0 ∧ 0 < linearCoeffRat V ij.2)).image
      fun ij ↦ coneEdgeVertex V ij.1 ij.2

/-- Common positive integer denominator clearing every coordinate denominator of `coneRatVerts V`.
-/
def coneCommonDenom {p n : ℕ} (V : ValenceSchema p (n + 1)) : ℕ :=
  ∏ v ∈ coneRatVerts V, ∏ i : Fin n, (v i).den

/-- Integer vertices obtained by scaling `coneRatVerts V` by `coneCommonDenom V`. -/
def coneIntVerts {p n : ℕ} (V : ValenceSchema p (n + 1)) : Finset (Fin n → ℤ) :=
  (coneRatVerts V).image fun v i ↦ ((coneCommonDenom V / (v i).den : ℕ) : ℤ) * (v i).num

private def castRatVec {n : ℕ} (v : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (v i : ℝ)

private lemma castRatVec_coneProjVertex {n : ℕ} (j : Fin (n + 1)) :
    castRatVec (coneProjVertex j) = Fin.cases 0 (fun i ↦ Pi.single i (1 : ℝ)) j := by
  cases j using Fin.cases with
  | zero => ext i; simp [castRatVec, coneProjVertex]
  | succ i₀ =>
    ext i; simp only [castRatVec, coneProjVertex, Fin.cases_succ]
    by_cases h : i = i₀ <;> simp [h]

private lemma coneProjVertex_mem_stdSimplexSet {n : ℕ} (j : Fin (n + 1)) :
    castRatVec (coneProjVertex j) ∈ TauCeti.Hyperboloid.stdSimplexSet n := by
  rw [castRatVec_coneProjVertex]
  cases j using Fin.cases with
  | zero => simp
  | succ i₀ =>
    rw [TauCeti.Hyperboloid.mem_stdSimplexSet]
    refine ⟨fun i ↦ ?_, by simp⟩
    by_cases h : i = i₀ <;> simp [h]

private lemma baryCoord_coneProjVertex {n : ℕ} (j : Fin (n + 1)) :
    TauCeti.Hyperboloid.baryCoord (castRatVec (coneProjVertex j)) = Pi.single j (1 : ℝ) := by
  rw [castRatVec_coneProjVertex]
  cases j using Fin.cases with
  | zero =>
    ext k; cases k using Fin.cases with
    | zero => simp [TauCeti.Hyperboloid.baryCoord_zero]
    | succ i => simp [TauCeti.Hyperboloid.baryCoord_succ]
  | succ i₀ =>
    ext k; cases k using Fin.cases with
    | zero => simp [TauCeti.Hyperboloid.baryCoord_zero]
    | succ i =>
      rw [TauCeti.Hyperboloid.baryCoord_succ]
      by_cases h : i = i₀
      · subst h; simp
      · have hne : i.succ ≠ i₀.succ := fun heq ↦ h (Fin.succ_injective _ heq)
        simp [h, hne]

private lemma coneLinearFun_coneProjVertex {p n : ℕ} (V : ValenceSchema p (n + 1))
    (j : Fin (n + 1)) :
    coneLinearFun V (castRatVec (coneProjVertex j)) = linearCoeff V j := by
  rw [coneLinearFun_def, baryCoord_coneProjVertex, Finset.sum_eq_single j
    (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun hm ↦ absurd (Finset.mem_univ j) hm)]
  simp

private lemma eq_sum_baryCoord_coneProjVertex {n : ℕ} (u : Fin n → ℝ) :
    u = ∑ j : Fin (n + 1), TauCeti.Hyperboloid.baryCoord u j • castRatVec (coneProjVertex j) := by
  ext i
  rw [Finset.sum_apply, Fin.sum_univ_succ]
  have hz : (TauCeti.Hyperboloid.baryCoord u 0 • castRatVec (coneProjVertex 0)) i = 0 := by
    simp [castRatVec_coneProjVertex]
  rw [hz, zero_add]
  have hs : (∑ j : Fin n,
      (TauCeti.Hyperboloid.baryCoord u j.succ • castRatVec (coneProjVertex j.succ)) i) =
      ∑ j : Fin n, (if j = i then u i else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, TauCeti.Hyperboloid.baryCoord_succ,
        castRatVec_coneProjVertex, Fin.cases_succ]
      by_cases h : j = i
      · subst h; simp
      · simp [h]
  rw [hs, Finset.sum_ite_eq']; simp

private lemma coneCommonDenom_pos {p n : ℕ} (V : ValenceSchema p (n + 1)) :
    0 < coneCommonDenom V := by
  rw [coneCommonDenom]
  exact Finset.prod_pos fun v _ ↦ Finset.prod_pos fun i _ ↦ (v i).pos

private lemma coneRatVerts_nonempty {p n : ℕ} (V : ValenceSchema p (n + 1))
    {j₀ : Fin (n + 1)} (heff : IsEfficientBlock V j₀) :
    (coneRatVerts V).Nonempty := by
  have hj₀_rat : linearCoeffRat V j₀ ≤ 0 := by
    rw [isEfficientBlock_iff_rat] at heff; exact heff.le
  exact ⟨coneProjVertex j₀, Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_rat⟩, rfl⟩)⟩

private lemma projectedConeSimplex_eq_convexHull_coneRatVerts {p n : ℕ}
    (V : ValenceSchema p (n + 1)) :
    projectedConeSimplex V = convexHull ℝ (castRatVec '' (coneRatVerts V : Set (Fin n → ℚ))) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro u hu
    rw [mem_projectedConeSimplex] at hu
    let y : Fin (n + 1) → ℝ := TauCeti.Hyperboloid.baryCoord u
    have hy0 : ∀ j, 0 ≤ y j := TauCeti.Hyperboloid.baryCoord_nonneg_of_mem hu.1
    have hysum : ∑ j : Fin (n + 1), y j = 1 := TauCeti.Hyperboloid.sum_baryCoord u
    have hylin : ∑ j : Fin (n + 1), linearCoeff V j * y j ≤ 0 := hu.2
    let Neg := Finset.univ.filter fun j : Fin (n + 1) ↦ linearCoeffRat V j < 0
    let Zero := Finset.univ.filter fun j : Fin (n + 1) ↦ linearCoeffRat V j = 0
    let NonPos := Finset.univ.filter fun j : Fin (n + 1) ↦ linearCoeffRat V j ≤ 0
    let Pos := Finset.univ.filter fun j : Fin (n + 1) ↦ 0 < linearCoeffRat V j
    have hc_lt : ∀ j : Fin (n + 1), j ∈ Neg ↔ linearCoeff V j < 0 := fun j ↦ by
      simp [Neg, ← linearCoeffRat_cast]
    have hc_eq : ∀ j : Fin (n + 1), j ∈ Zero ↔ linearCoeff V j = 0 := fun j ↦ by
      simp only [Zero, Finset.mem_filter, Finset.mem_univ, true_and, ← linearCoeffRat_cast]
      exact_mod_cast Iff.rfl
    have hc_gt : ∀ j : Fin (n + 1), j ∈ Pos ↔ 0 < linearCoeff V j := fun j ↦ by
      simp [Pos, ← linearCoeffRat_cast]
    let Psum : ℝ := ∑ j ∈ Pos, linearCoeff V j * y j
    let Nsum : ℝ := ∑ i ∈ Neg, (-linearCoeff V i) * y i
    have hP_nonneg : 0 ≤ Psum := Finset.sum_nonneg fun j hj ↦
      mul_nonneg ((hc_gt j).mp hj).le (hy0 j)
    have hN_nonneg : 0 ≤ Nsum := Finset.sum_nonneg fun i hi ↦
      mul_nonneg (neg_nonneg.mpr ((hc_lt i).mp hi).le) (hy0 i)
    have hPN : Psum - Nsum = ∑ j : Fin (n + 1), linearCoeff V j * y j := by
      have hpart : ∑ j : Fin (n + 1), linearCoeff V j * y j =
          (∑ j ∈ Pos, linearCoeff V j * y j) +
            (∑ j ∈ Neg, linearCoeff V j * y j) +
            ∑ j ∈ Zero, linearCoeff V j * y j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < linearCoeffRat V j)]
        have hnotpos : (Finset.univ.filter fun j : Fin (n + 1) ↦ ¬ 0 < linearCoeffRat V j) =
            Neg ∪ Zero := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Neg,
            Zero, not_lt]
          exact le_iff_lt_or_eq
        have hdisj : Disjoint Neg Zero := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2
        rw [hnotpos, Finset.sum_union hdisj]; ring
      have hzero : ∑ j ∈ Zero, linearCoeff V j * y j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [(hc_eq j).mp hj, zero_mul]
      rw [hpart, hzero, add_zero]
      simp [Psum, Nsum, Finset.sum_neg_distrib, sub_eq_add_neg]
    have hP_le_N : Psum ≤ Nsum := by linarith
    have hv_mem_np : ∀ i ∈ NonPos,
        castRatVec (coneProjVertex i) ∈ castRatVec '' (coneRatVerts V : Set (Fin n → ℚ)) :=
      fun i hi ↦ ⟨coneProjVertex i, Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, hi, rfl⟩), rfl⟩
    by_cases hP0 : Psum = 0
    · have hy_pos_zero : ∀ j ∈ Pos, y j = 0 := fun j hj ↦ by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun l hl ↦
          mul_nonneg ((hc_gt l).mp hl).le (hy0 l)).mp hP0 j hj
        exact (mul_eq_zero.mp hterm).resolve_left ((hc_gt j).mp hj).ne'
      have hu_eq : u = ∑ i ∈ NonPos, y i • castRatVec (coneProjVertex i) := by
        rw [eq_sum_baryCoord_coneProjVertex u,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (n + 1) ↦ linearCoeffRat V j ≤ 0)]
        have hnot_np :
            (Finset.univ.filter fun j : Fin (n + 1) ↦ ¬ linearCoeffRat V j ≤ 0) = Pos := by
          ext j; simp [Pos, not_le]
        have hzero_tail : ∑ j ∈ Pos, y j • castRatVec (coneProjVertex j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by rw [hy_pos_zero j hj, zero_smul]
        change ∑ j ∈ NonPos, _ + ∑ j ∈ Finset.univ.filter _, _ = _
        rw [hnot_np, hzero_tail, add_zero]
      have hsum_np : ∑ i ∈ NonPos, y i = 1 := by
        rw [← hysum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (n + 1) ↦ linearCoeffRat V j ≤ 0)]
        have hnot_np :
            (Finset.univ.filter fun j : Fin (n + 1) ↦ ¬ linearCoeffRat V j ≤ 0) = Pos := by
          ext j; simp [Pos, not_le]
        have hz : ∑ j ∈ Pos, y j = 0 := Finset.sum_eq_zero hy_pos_zero
        change _ = ∑ i ∈ NonPos, y i + ∑ j ∈ Finset.univ.filter _, y j
        rw [hnot_np, hz, add_zero]
      exact hu_eq ▸ (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hy0 i) hsum_np
        fun i hi ↦ subset_convexHull ℝ _ (hv_mem_np i hi)
    · have hP_pos : 0 < Psum := lt_of_le_of_ne hP_nonneg (Ne.symm hP0)
      have hN_pos : 0 < Nsum := lt_of_lt_of_le hP_pos hP_le_N
      let r : ℝ := Psum / Nsum
      have hr0 : 0 ≤ r := div_nonneg hP_pos.le hN_pos.le
      have hr1 : r ≤ 1 := (div_le_one hN_pos).mpr hP_le_N
      let NP := (Finset.univ : Finset (Fin (n + 1))) ×ˢ Finset.univ |>.filter
        (fun ij ↦ linearCoeffRat V ij.1 < 0 ∧ 0 < linearCoeffRat V ij.2)
      have hNP_eq : NP = Neg ×ˢ Pos := by
        ext ⟨i, j⟩; simp [NP, Neg, Pos]
      let wNP : Fin (n + 1) × Fin (n + 1) → ℝ := fun ij ↦
        r * y ij.1 * y ij.2 * (linearCoeff V ij.2 - linearCoeff V ij.1) / Psum
      have hwNP_nn : ∀ ij ∈ NP, 0 ≤ wNP ij := fun ij hij ↦ by
        rw [hNP_eq, Finset.mem_product] at hij
        have h1 : linearCoeff V ij.1 < 0 := (hc_lt ij.1).mp hij.1
        have h2 : 0 < linearCoeff V ij.2 := (hc_gt ij.2).mp hij.2
        have hdiff : 0 ≤ linearCoeff V ij.2 - linearCoeff V ij.1 := by linarith
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hr0 (hy0 ij.1)) (hy0 ij.2)) hdiff)
          hP_pos.le
      have h_edge_cast : ∀ ij ∈ NP, castRatVec (coneEdgeVertex V ij.1 ij.2) =
          (linearCoeff V ij.2 / (linearCoeff V ij.2 - linearCoeff V ij.1)) •
              castRatVec (coneProjVertex ij.1) +
            (-linearCoeff V ij.1 / (linearCoeff V ij.2 - linearCoeff V ij.1)) •
              castRatVec (coneProjVertex ij.2) := fun ij _ ↦ by
        ext k; simp only [castRatVec, coneEdgeVertex, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_neg, linearCoeffRat_cast]
      have h_edge_term : ∀ ij ∈ NP,
          wNP ij • castRatVec (coneEdgeVertex V ij.1 ij.2) =
            (r * y ij.1 * y ij.2 * linearCoeff V ij.2 / Psum) • castRatVec (coneProjVertex ij.1) +
              (r * y ij.1 * y ij.2 * (-linearCoeff V ij.1) / Psum) •
                castRatVec (coneProjVertex ij.2) := fun ij hij ↦ by
        rw [h_edge_cast ij hij]
        rw [hNP_eq, Finset.mem_product] at hij
        have hd0 : linearCoeff V ij.2 - linearCoeff V ij.1 ≠ 0 := by
          have h1 := (hc_lt ij.1).mp hij.1; have h2 := (hc_gt ij.2).mp hij.2; linarith
        rw [smul_add, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> simp only [wNP] <;> field_simp [hd0, hP_pos.ne']
      have hNP_sum_vec : (∑ ij ∈ NP, wNP ij • castRatVec (coneEdgeVertex V ij.1 ij.2)) =
          (∑ i ∈ Neg, (r * y i) • castRatVec (coneProjVertex i)) +
            ∑ j ∈ Pos, y j • castRatVec (coneProjVertex j) := by
        rw [Finset.sum_congr rfl h_edge_term, Finset.sum_add_distrib, hNP_eq, Finset.sum_product,
          Finset.sum_product_right]
        dsimp only
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_smul]
          congr 1
          have hP' : ∑ j ∈ Pos, r * y i * y j * linearCoeff V j / Psum =
              (r * y i / Psum) * Psum := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by dsimp [Psum]; ring
          rw [hP', div_mul_cancel₀ _ hP_pos.ne']
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_smul]
          congr 1
          have hN' : ∑ i ∈ Neg, r * y i * y j * (-linearCoeff V i) / Psum =
              (r * y j / Psum) * Nsum := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hN']
          dsimp only [r]
          field_simp [hN_pos.ne', hP_pos.ne']
      have hNP_sum_w : ∑ ij ∈ NP, wNP ij = r * (∑ i ∈ Neg, y i) + ∑ j ∈ Pos, y j := by
        rw [hNP_eq, Finset.sum_product]
        have h1 : ∀ ij : Fin (n + 1) × Fin (n + 1), wNP ij =
            (r * y ij.1 * (linearCoeff V ij.2 * y ij.2) / Psum) +
              (r * ((-linearCoeff V ij.1) * y ij.1) * y ij.2 / Psum) := fun ij ↦ by
          dsimp only [wNP]; ring
        simp_rw [h1, Finset.sum_add_distrib]
        congr 1
        · calc
            ∑ i ∈ Neg, ∑ j ∈ Pos, r * y i * (linearCoeff V j * y j) / Psum
              = ∑ i ∈ Neg, (r * y i / Psum) * Psum := Finset.sum_congr rfl fun i _ ↦ by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = ∑ i ∈ Neg, r * y i :=
                  Finset.sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ hP_pos.ne'
            _ = r * ∑ i ∈ Neg, y i := by rw [Finset.mul_sum]
        · rw [Finset.sum_comm]
          calc
            ∑ j ∈ Pos, ∑ i ∈ Neg, r * (-linearCoeff V i * y i) * y j / Psum
              = ∑ j ∈ Pos, (r * y j / Psum) * Nsum := Finset.sum_congr rfl fun j _ ↦ by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
            _ = ∑ j ∈ Pos, y j := Finset.sum_congr rfl fun j _ ↦ by
                  dsimp only [r]; field_simp [hN_pos.ne', hP_pos.ne']
      let K := convexHull ℝ (castRatVec '' (coneRatVerts V : Set (Fin n → ℚ)))
      have hdisj_NZ : Disjoint Neg Zero := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2
      have hNP_union : NonPos = Neg ∪ Zero := by
        ext j; simp only [NonPos, Neg, Zero, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        exact le_iff_lt_or_eq
      let w0 : Fin (n + 1) → ℝ := fun i ↦ if i ∈ Neg then (1 - r) * y i else y i
      have hw0_nn : ∀ i ∈ NonPos, 0 ≤ w0 i := fun i _ ↦ by
        dsimp only [w0]; split_ifs
        · exact mul_nonneg (sub_nonneg.mpr hr1) (hy0 i)
        · exact hy0 i
      have hsum_all : (∑ i ∈ NonPos, w0 i) + (∑ ij ∈ NP, wNP ij) = 1 := by
        rw [hNP_union, Finset.sum_union hdisj_NZ, hNP_sum_w]
        have hNeg : ∑ i ∈ Neg, w0 i = (1 - r) * ∑ i ∈ Neg, y i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [w0, hi]
        have hZero : ∑ i ∈ Zero, w0 i = ∑ i ∈ Zero, y i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hnot : i ∉ Neg := Finset.disjoint_right.mp hdisj_NZ hi
            simp [w0, hnot]
        rw [hNeg, hZero]
        have hpart : (∑ i ∈ Neg, y i) + (∑ i ∈ Zero, y i) + (∑ j ∈ Pos, y j) = 1 := by
          rw [← Finset.sum_union hdisj_NZ, ← hNP_union, ← hysum]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (n + 1) ↦ linearCoeffRat V j ≤ 0)]
          have hnot :
              (Finset.univ.filter fun j : Fin (n + 1) ↦ ¬ linearCoeffRat V j ≤ 0) = Pos := by
            ext j; simp [Pos, not_le]
          change (∑ i ∈ NonPos, y i) + (∑ j ∈ Finset.univ.filter _, y j) = _
          rw [hnot]
        linarith
      have hu_combo : u = (∑ i ∈ NonPos, w0 i • castRatVec (coneProjVertex i)) +
          ∑ ij ∈ NP, wNP ij • castRatVec (coneEdgeVertex V ij.1 ij.2) := by
        rw [hNP_sum_vec, hNP_union, Finset.sum_union hdisj_NZ]
        have hNeg : ∑ i ∈ Neg, w0 i • castRatVec (coneProjVertex i) =
            ∑ i ∈ Neg, ((1 - r) * y i) • castRatVec (coneProjVertex i) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [w0, hi]
        have hZero : ∑ i ∈ Zero, w0 i • castRatVec (coneProjVertex i) =
            ∑ i ∈ Zero, y i • castRatVec (coneProjVertex i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hnot : i ∉ Neg := Finset.disjoint_right.mp hdisj_NZ hi
            simp [w0, hnot]
        rw [hNeg, hZero]
        have hcombNeg : ∑ i ∈ Neg, ((1 - r) * y i) • castRatVec (coneProjVertex i) +
            ∑ i ∈ Neg, (r * y i) • castRatVec (coneProjVertex i) =
            ∑ i ∈ Neg, y i • castRatVec (coneProjVertex i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [← add_smul]; congr 1; ring
        have hpart : (∑ i ∈ Neg, y i • castRatVec (coneProjVertex i)) +
            (∑ i ∈ Zero, y i • castRatVec (coneProjVertex i)) +
            (∑ j ∈ Pos, y j • castRatVec (coneProjVertex j)) = u := by
          rw [← Finset.sum_union hdisj_NZ, ← hNP_union]
          rw [eq_sum_baryCoord_coneProjVertex u]
          symm
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (n + 1) ↦ linearCoeffRat V j ≤ 0)]
          have hnot :
              (Finset.univ.filter fun j : Fin (n + 1) ↦ ¬ linearCoeffRat V j ≤ 0) = Pos := by
            ext j; simp [Pos, not_le]
          change ∑ i ∈ NonPos, _ + ∑ j ∈ Finset.univ.filter _, _ = _
          rw [hnot]
        calc
          u = (∑ i ∈ Neg, y i • castRatVec (coneProjVertex i)) +
                (∑ i ∈ Zero, y i • castRatVec (coneProjVertex i)) +
                (∑ j ∈ Pos, y j • castRatVec (coneProjVertex j)) := hpart.symm
          _ = (∑ i ∈ Neg, ((1 - r) * y i) • castRatVec (coneProjVertex i) +
                ∑ i ∈ Neg, (r * y i) • castRatVec (coneProjVertex i)) +
                (∑ i ∈ Zero, y i • castRatVec (coneProjVertex i)) +
                (∑ j ∈ Pos, y j • castRatVec (coneProjVertex j)) := by rw [hcombNeg]
          _ = _ := by abel
      let g : Fin (n + 1) ⊕ Fin (n + 1) × Fin (n + 1) → Fin n → ℝ :=
        Sum.elim (fun i ↦ castRatVec (coneProjVertex i))
          (fun ij ↦ castRatVec (coneEdgeVertex V ij.1 ij.2))
      let wg : Fin (n + 1) ⊕ Fin (n + 1) × Fin (n + 1) → ℝ := Sum.elim w0 wNP
      let Sidx : Finset (Fin (n + 1) ⊕ Fin (n + 1) × Fin (n + 1)) :=
        NonPos.disjSum NP
      have hwg_nn : ∀ s ∈ Sidx, 0 ≤ wg s := fun s hs ↦ by
        rcases Finset.mem_disjSum.mp hs with ⟨i, hi, rfl⟩ | ⟨ij, hij, rfl⟩
        · exact hw0_nn i hi
        · exact hwNP_nn ij hij
      have hwg_sum : ∑ s ∈ Sidx, wg s = 1 := by
        rw [Finset.sum_disjSum]; exact hsum_all
      have hg_mem :
          ∀ s ∈ Sidx, g s ∈ castRatVec '' (coneRatVerts V : Set (Fin n → ℚ)) := fun s hs ↦ by
        rcases Finset.mem_disjSum.mp hs with ⟨i, hi, rfl⟩ | ⟨ij, hij, rfl⟩
        · exact hv_mem_np i hi
        · exact ⟨coneEdgeVertex V ij.1 ij.2,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ij, hij, rfl⟩), rfl⟩
      have hu_g : u = ∑ s ∈ Sidx, wg s • g s := by
        rw [Finset.sum_disjSum]; exact hu_combo
      exact hu_g ▸ (convex_convexHull ℝ _).sum_mem hwg_nn hwg_sum
        fun s hs ↦ subset_convexHull ℝ _ (hg_mem s hs)
  · refine convexHull_min ?_ (convex_projectedThresholdSlice V 0)
    rintro _ ⟨v, hv, rfl⟩
    rw [coneRatVerts, Finset.mem_coe, Finset.mem_union] at hv
    rcases hv with hv1 | hv2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv1
      have hi_le : linearCoeff V i ≤ 0 := by
        rw [← linearCoeffRat_cast]; exact_mod_cast (Finset.mem_filter.mp hi).2
      exact ⟨coneProjVertex_mem_stdSimplexSet i, (coneLinearFun_coneProjVertex V i).symm ▸ hi_le⟩
    · obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hv2
      have h1 : linearCoeff V ij.1 < 0 := by
        rw [← linearCoeffRat_cast]; exact_mod_cast (Finset.mem_filter.mp hij).2.1
      have h2 : 0 < linearCoeff V ij.2 := by
        rw [← linearCoeffRat_cast]; exact_mod_cast (Finset.mem_filter.mp hij).2.2
      have hdpos : 0 < linearCoeff V ij.2 - linearCoeff V ij.1 := by linarith
      let a : ℝ := linearCoeff V ij.2 / (linearCoeff V ij.2 - linearCoeff V ij.1)
      let b : ℝ := (-linearCoeff V ij.1) / (linearCoeff V ij.2 - linearCoeff V ij.1)
      have ha0 : 0 ≤ a := div_nonneg h2.le hdpos.le
      have hb0 : 0 ≤ b := div_nonneg (neg_nonneg.mpr h1.le) hdpos.le
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hdpos.ne']; ring
      have hcast_eq : castRatVec (coneEdgeVertex V ij.1 ij.2) =
          a • castRatVec (coneProjVertex ij.1) + b • castRatVec (coneProjVertex ij.2) := by
        ext k; simp only [castRatVec, coneEdgeVertex, a, b, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_neg,
          linearCoeffRat_cast]
      refine ⟨hcast_eq ▸ convex_stdSimplexSet n (coneProjVertex_mem_stdSimplexSet ij.1)
        (coneProjVertex_mem_stdSimplexSet ij.2) ha0 hb0 hab, ?_⟩
      rw [hcast_eq, coneLinearFun_affine_comb V hab, coneLinearFun_coneProjVertex,
        coneLinearFun_coneProjVertex]
      have h0 : a * linearCoeff V ij.1 + b * linearCoeff V ij.2 = 0 := by
        dsimp only [a, b]; field_simp [hdpos.ne']; ring
      exact h0.le

/-- **Rationality of `projectedConeSimplex V`**: whenever `∃ j₀, IsEfficientBlock V j₀`, scaling
by `q = coneCommonDenom V > 0` yields the nonempty lattice polytope `latticePolytope
(coneIntVerts V)`. -/
theorem projectedConeSimplex_eq_rational_latticePolytope {p n : ℕ} (V : ValenceSchema p (n + 1))
    {j₀ : Fin (n + 1)} (heff : IsEfficientBlock V j₀) :
    0 < coneCommonDenom V ∧ (coneIntVerts V).Nonempty ∧
      ((coneCommonDenom V : ℝ) • projectedConeSimplex V =
        LatticePolytope.latticePolytope (coneIntVerts V)) := by
  let q := coneCommonDenom V
  have hq : 0 < q := coneCommonDenom_pos V
  have hne : (coneIntVerts V).Nonempty := (coneRatVerts_nonempty V heff).image _
  refine ⟨hq, hne, ?_⟩
  rw [projectedConeSimplex_eq_convexHull_coneRatVerts]
  have hlin : (q : ℝ) • convexHull ℝ (castRatVec '' (coneRatVerts V : Set (Fin n → ℚ))) =
      convexHull ℝ ((q : ℝ) • (castRatVec '' (coneRatVerts V : Set (Fin n → ℚ)))) := by
    let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.lsmul ℝ (Fin n → ℝ) (q : ℝ)
    change f '' convexHull ℝ (castRatVec '' (coneRatVerts V : Set (Fin n → ℚ))) =
      convexHull ℝ (f '' (castRatVec '' (coneRatVerts V : Set (Fin n → ℚ))))
    exact LinearMap.image_convexHull f _
  rw [hlin, LatticePolytope.latticePolytope_def]
  congr 1
  ext x
  simp only [Set.mem_smul_set, Set.mem_image, Finset.mem_coe, coneIntVerts, Finset.mem_image,
    LatticePolytope.intCast_def]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨fun i ↦ ((q / (v i).den : ℕ) : ℤ) * (v i).num, ⟨v, hv, rfl⟩, funext fun i ↦ ?_⟩
    have hdvd : (v i).den ∣ q :=
      (Finset.dvd_prod_of_mem (fun j : Fin n ↦ (v j).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun w : Fin n → ℚ ↦ ∏ j : Fin n, (w j).den) hv)
    have hmul : (q / (v i).den : ℕ) * (v i).den = q := Nat.div_mul_cancel hdvd
    have hden0 : ((v i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).pos.ne'
    have hvq : ((v i : ℚ) : ℝ) = ((v i).num : ℝ) / ((v i).den : ℝ) := Rat.cast_def (v i)
    have hmulR : ((q / (v i).den : ℕ) : ℝ) * ((v i).den : ℝ) = (q : ℝ) := by exact_mod_cast hmul
    simp only [Pi.smul_apply, smul_eq_mul, castRatVec, Int.cast_mul, Int.cast_natCast, hvq]
    calc
      ((q / (v i).den : ℕ) : ℝ) * ((v i).num : ℝ)
        = (((q / (v i).den : ℕ) : ℝ) * ((v i).den : ℝ)) * ((v i).num : ℝ) / ((v i).den : ℝ) := by
            field_simp [hden0]
      _ = (q : ℝ) * (((v i).num : ℝ) / ((v i).den : ℝ)) := by rw [hmulR]; ring
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨castRatVec v, ⟨v, hv, rfl⟩, funext fun i ↦ ?_⟩
    have hdvd : (v i).den ∣ q :=
      (Finset.dvd_prod_of_mem (fun j : Fin n ↦ (v j).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun w : Fin n → ℚ ↦ ∏ j : Fin n, (w j).den) hv)
    have hmul : (q / (v i).den : ℕ) * (v i).den = q := Nat.div_mul_cancel hdvd
    have hden0 : ((v i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).pos.ne'
    have hvq : ((v i : ℚ) : ℝ) = ((v i).num : ℝ) / ((v i).den : ℝ) := Rat.cast_def (v i)
    have hmulR : ((q / (v i).den : ℕ) : ℝ) * ((v i).den : ℝ) = (q : ℝ) := by exact_mod_cast hmul
    simp only [Pi.smul_apply, smul_eq_mul, castRatVec, Int.cast_mul, Int.cast_natCast, hvq]
    calc
      (q : ℝ) * (((v i).num : ℝ) / ((v i).den : ℝ))
        = (((q / (v i).den : ℕ) : ℝ) * ((v i).den : ℝ)) *
            (((v i).num : ℝ) / ((v i).den : ℝ)) := by rw [hmulR]
      _ = ((q / (v i).den : ℕ) : ℝ) * ((v i).num : ℝ) := by field_simp [hden0]

/-- **Proposition 6.5 (`prop:ehrhart`, Full Multi-Residue Quasi-Polynomiality)**: for any
`V : ValenceSchema p (n + 1)` with an efficient building block `j₀`, there exists a positive
period `q > 0` such that for **every** residue class `r : Fin q`,
`ehrCount (projectedConeSimplex V)` on `k * q + r.1` agrees identically for all `k : ℕ` with a
polynomial `P_r : ℝ[X]` of exact degree `n` and leading coefficient
`(1 - asymptoticZombieFraction V) / (n.factorial : ℝ)`. -/
theorem ehrhart_projectedConeSimplex {p n : ℕ} (V : ValenceSchema p (n + 1))
    {j₀ : Fin (n + 1)} (heff : IsEfficientBlock V j₀) :
    ∃ q : ℕ, 0 < q ∧ ∀ r : Fin q, ∃ P_r : ℝ[X], P_r.natDegree = n ∧
      (∀ k : ℕ, (LatticePolytope.ehrCount (projectedConeSimplex V) (k * q + r.1) : ℝ) =
        P_r.eval ((k * q + r.1 : ℕ) : ℝ)) ∧
      P_r.coeff n = (1 - asymptoticZombieFraction V) / (n.factorial : ℝ) := by
  have hdim := affineDim_projectedConeSimplex V heff
  obtain ⟨hq, hne, hscale⟩ := projectedConeSimplex_eq_rational_latticePolytope V heff
  have hpos := (efficient_block_pos_cone_volume V heff).1
  refine ⟨coneCommonDenom V, hq, fun r ↦ ?_⟩
  obtain ⟨P_r, hdeg_le, heval, hcoeff⟩ :=
    ehrhart_rationalPolytope_quasiPoly hq (projectedConeSimplex V) hne hscale r
  have hcoeff_eq : P_r.coeff n = (1 - asymptoticZombieFraction V) / (n.factorial : ℝ) := by
    rw [hcoeff hdim, ehrhart_leading_coeff V]
  have hcoeff_ne : P_r.coeff n ≠ 0 := by
    rw [hcoeff hdim]; exact hpos.ne'
  have hdeg_eq : P_r.natDegree = n :=
    le_antisymm (hdim ▸ hdeg_le) (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
  exact ⟨P_r, hdeg_eq, heval, hcoeff_eq⟩

/-- Concrete Proposition 6.5 instantiation on `twoAtomSchema` (`n = 2`, period `q > 0`, exact degree
`2`, and leading coefficient `(1 - z_∞) / 2` across every residue class `r : Fin q`). -/
theorem twoAtomSchema_ehrhart_quasiPoly :
    ∃ q : ℕ, 0 < q ∧ ∀ r : Fin q, ∃ P_r : ℝ[X], P_r.natDegree = 2 ∧
      (∀ k : ℕ, (LatticePolytope.ehrCount (projectedConeSimplex twoAtomSchema) (k * q + r.1) : ℝ) =
        P_r.eval ((k * q + r.1 : ℕ) : ℝ)) ∧
      P_r.coeff 2 = (1 - asymptoticZombieFraction twoAtomSchema) / (2 : ℝ) := by
  simpa using ehrhart_projectedConeSimplex twoAtomSchema twoAtomSchema_coeffs.2.2.2.1

end ProjectedConeRationality

end Papers.arxiv_2606_21363
