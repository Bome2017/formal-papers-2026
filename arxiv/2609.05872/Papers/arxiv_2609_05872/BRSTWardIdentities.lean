module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05872.BRSTDifferentials

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BRST Ward Identities

Formalizes Propositions 4.10, 4.11, and 4.14 (Section 4) of Jiuhe Liu,
"An Algebraic Proof of Gauge-Fixing Independence" (`arXiv:2609.05872v1`):

* Proposition 4.10 (`wickExpectation_brstQC_ofGhost`): Grassmann unimodular Ward identity
  $\langle Q_C(u) \rangle_{B, P} =
    \langle \frac{1}{2} f_{cd}^a c^c c^d P_a^b \bar{c}_b u \rangle_{B, P}$;
* Proposition 4.11 (`wickExpectation_brstQC_ward`): full Chevalley--Eilenberg Ward identity for
  invariant densities $\rho$;
* Proposition 4.14 (`wickExpectation_brstQD_ward`): Koszul--de Rham Ward identity
  $\langle -c^a M_b P_a^b \theta + Q_D(\theta) \rangle_{B, P} = 0$.

## Main declarations

* `ghostWick_ghostContractCBar`: Grassmann cofactor contraction identity.
* `wickExpectation_brstQC_ofGhost`: Proposition 4.10.
* `wickExpectation_brstQC_ward`: Proposition 4.11.
* `wickExpectation_brstQD_ward`: Proposition 4.14.

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Proposition 4.10 (lines 544--584), Proposition 4.11 (lines 593--621), and
  Proposition 4.14 (lines 653--686) of `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators
open FormalBRSTSeries

section WardIdentities

variable {A : Type*} [CommRing A] [Algebra ℂ A] {n m : ℕ}

omit [Algebra ℂ A] in
private theorem ghostCProd_cons {M : ℕ} (a : Fin m) (s : Fin M → Fin m) :
    (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) a s) : GhostAlgebra A m) =
      ghostC a * ghostCProd s := by
  rw [ghostCProd_succ]
  have htail : Fin.cons (α := fun _ ↦ Fin m) a s ∘ Fin.succ = s := by ext x; rfl
  rw [htail]
  rfl

omit [Algebra ℂ A] in
private theorem ghostCBarProd_cons {M : ℕ} (b : Fin m) (t : Fin M → Fin m) :
    (ghostCBarProd (Fin.cons (α := fun _ ↦ Fin m) b t) : GhostAlgebra A m) =
      ghostCBar b * ghostCBarProd t := by
  rw [ghostCBarProd_succ]
  have htail : Fin.cons (α := fun _ ↦ Fin m) b t ∘ Fin.succ = t := by ext x; rfl
  rw [htail]
  rfl

omit [Algebra ℂ A] in
private theorem ofGhost_sum {ι : Type*} (S : Finset ι) (F : ι → GhostAlgebra A m) :
    (ofGhost (∑ i ∈ S, F i) : FormalBRSTSeries A n m) = ∑ i ∈ S, ofGhost (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ofGhost_def]
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, ofGhost_def, monomial_add, ← ofGhost_def, ← ofGhost_def,
      ih, Finset.sum_insert hx]

omit [Algebra ℂ A] in
/-- Grassmann cofactor contraction identity underlying Proposition 4.14: for invertible $P$,
$\langle \iota_{\partial / \partial \bar{c}_b}(u) \rangle_P =
  \sum_a P_a^b \langle c^a u \rangle_P$. -/
theorem ghostWick_ghostContractCBar {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    (b : Fin m) (u : GhostAlgebra A m) :
    ghostWick P (ghostContractCBar b u) =
      ∑ a : Fin m, P a b * ghostWick P (ghostC a * u) := by
  let lhsMap : GhostAlgebra A m →ₗ[A] A := (ghostWick P).comp (ghostContractCBar b)
  let rhsMap : GhostAlgebra A m →ₗ[A] A :=
    ∑ a : Fin m, P a b • (ghostWick P).comp (LinearMap.mulLeft A (ghostC a))
  have heq : (ghostWick P (ghostContractCBar b u) =
      ∑ a : Fin m, P a b * ghostWick P (ghostC a * u)) ↔ lhsMap u = rhsMap u := by
    simp only [lhsMap, rhsMap, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, smul_eq_mul]
  rw [heq]
  have hu_mem := mem_ghostOrderedSpan u
  rw [ghostOrderedSpan_def] at hu_mem
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu_mem
  · rintro w ⟨M₁, M₂, s, t, rfl⟩
    dsimp only [lhsMap, rhsMap]
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, smul_eq_mul]
    by_cases hM : M₂ = M₁ + 1
    · subst hM
      rw [ghostContractCBar_mul, ghostContractCBar_ghostCProd, zero_mul, zero_add,
        ghostInvolute_ghostCProd, smul_mul_assoc, ghostContractCBar_ghostCBarProd,
        Finset.mul_sum, map_smul, map_sum, smul_eq_mul]
      have hrhs : ∀ a : Fin m,
          ghostWick P (ghostC a * (ghostCProd s * ghostCBarProd t)) =
            ∑ k : Fin (M₁ + 1),
              (-1 : A) ^ M₁ * (-1 : A) ^ (k : ℕ) * (P⁻¹) (t k) a *
                ghostWick P (ghostCProd s * ghostCBarProd (t ∘ k.succAbove)) := by
        intro a
        let s' : Fin (M₁ + 1) → Fin m := Fin.cons (α := fun _ ↦ Fin m) a s
        have hprod : (ghostC a * (ghostCProd s * ghostCBarProd t) : GhostAlgebra A m) =
            ghostCProd s' * ghostCBarProd t := by
          rw [← mul_assoc, ghostCProd_succ]
          rfl
        rw [hprod, ghostWick_row_expansion P s' t]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hs0 : s' 0 = a := rfl
        have hss : s' ∘ Fin.succ = s := by ext x; rfl
        have hsign : (-1 : A) ^ ((k : ℕ) + 1 + (M₁ + 1)) = (-1 : A) ^ M₁ * (-1 : A) ^ (k : ℕ) := by
          have hexp : (k : ℕ) + 1 + (M₁ + 1) = M₁ + (k : ℕ) + 2 := by omega
          rw [hexp, pow_add, pow_add]
          norm_num
        rw [hs0, hss, hsign]
      conv_rhs => rw [Finset.sum_congr rfl fun a _ ↦ by rw [hrhs a, Finset.mul_sum]]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmat : (∑ a : Fin m, P a b *
          ((-1 : A) ^ M₁ * (-1 : A) ^ (k : ℕ) * (P⁻¹) (t k) a *
            ghostWick P (ghostCProd s * ghostCBarProd (t ∘ k.succAbove)))) =
          ((-1 : A) ^ M₁ * (-1 : A) ^ (k : ℕ) *
            (∑ a : Fin m, (P⁻¹) (t k) a * P a b)) *
            ghostWick P (ghostCProd s * ghostCBarProd (t ∘ k.succAbove)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hmat]
      have hinvP : (∑ a : Fin m, (P⁻¹) (t k) a * P a b) = if t k = b then 1 else 0 := by
        have hm : (∑ a : Fin m, (P⁻¹) (t k) a * P a b) = (P⁻¹ * P) (t k) b :=
          Matrix.mul_apply.symm
        rw [hm, Matrix.nonsing_inv_mul P hPdet, Matrix.one_apply]
      rw [hinvP]
      split_ifs with htk
      · rw [mul_smul_comm, map_smul, smul_eq_mul]
        ring
      · simp
    · have hrhs0 : (∑ a : Fin m,
          P a b * ghostWick P (ghostC a * (ghostCProd s * ghostCBarProd t))) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        let s' : Fin (M₁ + 1) → Fin m := Fin.cons (α := fun _ ↦ Fin m) a s
        have hprod : (ghostC a * (ghostCProd s * ghostCBarProd t) : GhostAlgebra A m) =
            ghostCProd s' * ghostCBarProd t := by
          rw [← mul_assoc, ghostCProd_succ]; rfl
        rw [hprod, ghostWick_ghostCProd_mul_ghostCBarProd_of_ne P (Ne.symm hM), mul_zero]
      rw [hrhs0]
      cases M₂ with
      | zero =>
        simp [ghostCBarProd_zero]
      | succ K =>
        have hneK : M₁ ≠ K := fun heq ↦ hM (by omega)
        rw [ghostContractCBar_mul, ghostContractCBar_ghostCProd, zero_mul, zero_add,
          ghostInvolute_ghostCProd, smul_mul_assoc, ghostContractCBar_ghostCBarProd,
          Finset.mul_sum, map_smul, map_sum, smul_eq_mul]
        have hsum0 : (∑ k : Fin (K + 1), ghostWick P (ghostCProd s *
            if t k = b then (-1 : A) ^ (k : ℕ) • ghostCBarProd (t ∘ k.succAbove) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          split_ifs with htk
          · rw [mul_smul_comm, map_smul,
              ghostWick_ghostCProd_mul_ghostCBarProd_of_ne P hneK, smul_zero]
          · simp
        rw [hsum0, mul_zero]
  · simp
  · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
  · intro r x _ hx; rw [map_smul, map_smul, hx]

/-- **Proposition 4.10**: For invertible $P$, unimodular Lie structure constants $f_{cd}^a$, and any
$u \in \bigwedge^* A\{c, \bar{c}\}$,
$$\langle Q_C(u) \rangle_{B, P} =
  \left\langle \frac{1}{2} \sum_{a, b, c, d} f_{cd}^a c^c c^d P_a^b \bar{c}_b u
  \right\rangle_{B, P}.$$ -/
theorem wickExpectation_brstQC_ofGhost
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    {fStruct : Fin m → Fin m → Fin m → A} (hLie : IsUnimodularLieStructure fStruct)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m) (u : GhostAlgebra A m) :
    wickExpectation B P (brstQC fStruct D (ofGhost u)) =
      wickExpectation B P
        (halfSeries *
          (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
            ofCoeff (fStruct c d a * P a b) * varC c * varC d * varCBar b) *
          ofGhost u) := by
  let qElem : GhostAlgebra A m :=
    halfCoeff A • ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (fStruct c d a * P a b) • (ghostC c * ghostC d * ghostCBar b)
  have hrhs_ghost :
      halfSeries *
        (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
          (ofCoeff (fStruct c d a * P a b) : FormalBRSTSeries A n m) *
            varC c * varC d * varCBar b) *
        ofGhost u =
      ofGhost (qElem * u) := by
    rw [← ofGhost_mul]
    congr 1
    dsimp only [qElem]
    rw [halfSeries_def, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def, ofGhost_smul]
    congr 1
    rw [ofGhost_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ofGhost_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ofGhost_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ofGhost_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [ofGhost_smul, ← ofGhost_mul, ← ofGhost_mul, ← varC_def, ← varC_def, ← varCBar_def,
      Algebra.smul_def, algebraMap_eq_ofCoeff]
    simp only [mul_assoc]
  rw [brstQC_ofGhost, hrhs_ghost, wickExpectation_ofGhost, wickExpectation_ofGhost]
  congr 1
  let qcGhostMap : GhostAlgebra A m →ₗ[A] GhostAlgebra A m :=
    ∑ a : Fin m,
      (LinearMap.mulLeft A
        (-halfCoeff A • ∑ c : Fin m, ∑ d : Fin m, fStruct c d a • (ghostC c * ghostC d))).comp
        (ghostContractC a)
  let lhsMap : GhostAlgebra A m →ₗ[A] A := (ghostWick P).comp qcGhostMap
  let rhsMap : GhostAlgebra A m →ₗ[A] A := (ghostWick P).comp (LinearMap.mulLeft A qElem)
  have heq : (ghostWick P (∑ a : Fin m,
        (-halfCoeff A • ∑ c : Fin m, ∑ d : Fin m, fStruct c d a • (ghostC c * ghostC d)) *
          ghostContractC a u) =
      ghostWick P (qElem * u)) ↔ lhsMap u = rhsMap u := by
    simp only [lhsMap, rhsMap, qcGhostMap, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.mulLeft_apply]
  rw [heq]
  have hu_mem := mem_ghostOrderedSpan u
  rw [ghostOrderedSpan_def] at hu_mem
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu_mem
  · rintro w ⟨M₁, M₂, s, t, rfl⟩
    dsimp only [lhsMap, rhsMap, qcGhostMap, qElem]
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.mulLeft_apply]
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
    have hq_sum_expand :
        ghostWick P
          ((∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
            (fStruct c d a * P a b) • (ghostC c * ghostC d * ghostCBar b)) *
            (ghostCProd s * ghostCBarProd t)) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
          ghostWick P (((fStruct c d a * P a b) • (ghostC c * ghostC d * ghostCBar b)) *
            (ghostCProd s * ghostCBarProd t)) := by
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_mul, map_sum]
    rw [hq_sum_expand, map_sum]
    by_cases hM : M₂ = M₁ + 1
    · subst hM
      let s' : Fin m → Fin m → Fin (M₁ + 2) → Fin m := fun c d ↦
        Fin.cons (α := fun _ ↦ Fin m) c (Fin.cons (α := fun _ ↦ Fin m) d s)
      let t' : Fin m → Fin (M₁ + 2) → Fin m := fun b ↦
        Fin.cons (α := fun _ ↦ Fin m) b t
      have hterm_rhs : ∀ a b c d : Fin m,
          ghostWick P (((fStruct c d a * P a b) • (ghostC c * ghostC d * ghostCBar b)) *
            (ghostCProd s * ghostCBarProd t)) =
          (fStruct c d a * P a b) *
            (∑ l : Fin (M₁ + 2),
              (-1 : A) ^ ((l : ℕ) + 1) * (P⁻¹) b (s' c d l) *
                ghostWick P (ghostCProd (s' c d ∘ l.succAbove) * ghostCBarProd t)) := by
        intro a b c d
        rw [smul_mul_assoc, map_smul, smul_eq_mul]
        congr 1
        have hord : ((ghostC c * ghostC d * ghostCBar b) * (ghostCProd s * ghostCBarProd t) :
            GhostAlgebra A m) =
            (-1 : A) ^ M₁ • (ghostCProd (s' c d) * ghostCBarProd (t' b)) := by
          calc ((ghostC c * ghostC d * ghostCBar b) * (ghostCProd s * ghostCBarProd t) :
                GhostAlgebra A m)
              = ghostC c * (ghostC d * ((ghostCBar b * ghostCProd s) * ghostCBarProd t)) := by
                simp only [mul_assoc]
            _ = (-1 : A) ^ M₁ •
                  (ghostC c * (ghostC d * (ghostCProd s * (ghostCBar b * ghostCBarProd t)))) := by
                rw [ghostCBar_mul_ghostCProd b s, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
                  mul_assoc]
            _ = (-1 : A) ^ M₁ • (ghostCProd (s' c d) * ghostCBarProd (t' b)) := by
                dsimp only [s', t']
                rw [ghostCProd_cons, ghostCProd_cons, ghostCBarProd_cons]
                simp only [mul_assoc]
        rw [hord, map_smul, smul_eq_mul, ghostWick_col_expansion P (s' c d) (t' b),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have ht0 : t' b 0 = b := rfl
        have hts : t' b ∘ Fin.succ = t := by ext x; rfl
        have hsign : (-1 : A) ^ M₁ * (-1 : A) ^ ((l : ℕ) + 1 + (M₁ + 2)) =
            (-1 : A) ^ ((l : ℕ) + 1) := by
          have hexp : M₁ + ((l : ℕ) + 1 + (M₁ + 2)) = 2 * (M₁ + 1) + ((l : ℕ) + 1) := by omega
          rw [← pow_add, hexp, pow_add, pow_mul]
          norm_num
        rw [ht0, hts, ← mul_assoc, ← mul_assoc, hsign]
      have hrewrite_rhs :
          (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
            ghostWick P (((fStruct c d a * P a b) • (ghostC c * ghostC d * ghostCBar b)) *
              (ghostCProd s * ghostCBarProd t))) =
          ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
            (fStruct c d a * P a b) *
              (∑ l : Fin (M₁ + 2),
                (-1 : A) ^ ((l : ℕ) + 1) * (P⁻¹) b (s' c d l) *
                  ghostWick P (ghostCProd (s' c d ∘ l.succAbove) * ghostCBarProd t)) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ hterm_rhs a b c d
      rw [hrewrite_rhs]
      have hsplit_l : ∀ c d b : Fin m,
          (∑ l : Fin (M₁ + 2),
            (-1 : A) ^ ((l : ℕ) + 1) * (P⁻¹) b (s' c d l) *
              ghostWick P (ghostCProd (s' c d ∘ l.succAbove) * ghostCBarProd t)) =
          (-(P⁻¹) b c *
              ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) d s) * ghostCBarProd t)) +
          ((P⁻¹) b d *
              ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) c s) * ghostCBarProd t)) +
          (∑ k : Fin M₁,
            (-1 : A) ^ ((k : ℕ) + 1) * (P⁻¹) b (s k) *
              ghostWick P (ghostCProd (s' c d ∘ k.succ.succ.succAbove) * ghostCBarProd t)) := by
        intro c d b
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
        congr 1
        · congr 1
          · have hs0 : s' c d 0 = c := rfl
            have hsub0 : s' c d ∘ (0 : Fin (M₁ + 2)).succAbove =
                Fin.cons (α := fun _ ↦ Fin m) d s := by
              ext x; rfl
            rw [hs0, hsub0]
            simp
          · have hs1 : s' c d (Fin.succ 0) = d := rfl
            have hsub1 : s' c d ∘ (Fin.succ (0 : Fin (M₁ + 1))).succAbove =
                Fin.cons (α := fun _ ↦ Fin m) c s := by
              ext x
              refine Fin.cases ?_ (fun y ↦ ?_) x
              · simp [Function.comp_apply, s']
              · simp [Function.comp_apply, s']
            rw [hs1, hsub1]
            simp
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsk : s' c d k.succ.succ = s k := rfl
          have hsignk : (-1 : A) ^ ((k.succ.succ : ℕ) + 1) = (-1 : A) ^ ((k : ℕ) + 1) := by
            have hexp : (k.succ.succ : ℕ) + 1 = 2 + ((k : ℕ) + 1) := by simp; omega
            rw [hexp, pow_add]
            norm_num
          rw [hsk, hsignk]
      have hP_cancel : ∀ a x : Fin m,
          (∑ b : Fin m, P a b * (P⁻¹) b x) = if a = x then 1 else 0 := by
        intro a x
        have hm : (∑ b : Fin m, P a b * (P⁻¹) b x) = (P * P⁻¹) a x :=
          Matrix.mul_apply.symm
        rw [hm, Matrix.mul_nonsing_inv P hPdet, Matrix.one_apply]
      have hrhs_simp :
          (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
            (fStruct c d a * P a b) *
              (∑ l : Fin (M₁ + 2),
                (-1 : A) ^ ((l : ℕ) + 1) * (P⁻¹) b (s' c d l) *
                  ghostWick P (ghostCProd (s' c d ∘ l.succAbove) * ghostCBarProd t))) =
          ∑ k : Fin M₁, ∑ c : Fin m, ∑ d : Fin m,
            fStruct c d (s k) * (-1 : A) ^ ((k : ℕ) + 1) *
              ghostWick P (ghostCProd (s' c d ∘ k.succ.succ.succAbove) * ghostCBarProd t) := by
        have hstep1 :
            (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
              (fStruct c d a * P a b) *
                (∑ l : Fin (M₁ + 2),
                  (-1 : A) ^ ((l : ℕ) + 1) * (P⁻¹) b (s' c d l) *
                    ghostWick P (ghostCProd (s' c d ∘ l.succAbove) * ghostCBarProd t))) =
            ∑ c : Fin m, ∑ d : Fin m, ∑ a : Fin m, ∑ b : Fin m,
              fStruct c d a * (P a b *
                ((-(P⁻¹) b c *
                  ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) d s) * ghostCBarProd t)) +
                 ((P⁻¹) b d *
                  ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) c s) * ghostCBarProd t)) +
                 (∑ k : Fin M₁,
                  (-1 : A) ^ ((k : ℕ) + 1) * (P⁻¹) b (s k) *
                    ghostWick P (ghostCProd (s' c d ∘ k.succ.succ.succAbove) *
                      ghostCBarProd t)))) := by
          conv_lhs =>
            arg 2; ext a; rw [Finset.sum_comm]
            arg 2; ext c; rw [Finset.sum_comm]
          conv_lhs => rw [Finset.sum_comm]
          conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hsplit_l c d b, mul_assoc]
        rw [hstep1]
        have hinner_ab : ∀ c d : Fin m,
            (∑ a : Fin m, ∑ b : Fin m,
              fStruct c d a * (P a b *
                ((-(P⁻¹) b c *
                  ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) d s) * ghostCBarProd t)) +
                 ((P⁻¹) b d *
                  ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) c s) * ghostCBarProd t)) +
                 (∑ k : Fin M₁,
                  (-1 : A) ^ ((k : ℕ) + 1) * (P⁻¹) b (s k) *
                    ghostWick P (ghostCProd (s' c d ∘ k.succ.succ.succAbove) *
                      ghostCBarProd t))))) =
            (-fStruct c d c *
              ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) d s) * ghostCBarProd t)) +
            (fStruct c d d *
              ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) c s) * ghostCBarProd t)) +
            (∑ k : Fin M₁, fStruct c d (s k) * (-1 : A) ^ ((k : ℕ) + 1) *
              ghostWick P (ghostCProd (s' c d ∘ k.succ.succ.succAbove) *
                ghostCBarProd t)) := by
          intro c d
          have hb_eval : ∀ a : Fin m,
              (∑ b : Fin m, P a b *
                ((-(P⁻¹) b c *
                  ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) d s) * ghostCBarProd t)) +
                 ((P⁻¹) b d *
                  ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) c s) * ghostCBarProd t)) +
                 (∑ k : Fin M₁,
                  (-1 : A) ^ ((k : ℕ) + 1) * (P⁻¹) b (s k) *
                    ghostWick P (ghostCProd (s' c d ∘ k.succ.succ.succAbove) *
                      ghostCBarProd t)))) =
              (-(if a = c then 1 else 0) *
                ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) d s) * ghostCBarProd t)) +
              ((if a = d then 1 else 0) *
                ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) c s) * ghostCBarProd t)) +
              (∑ k : Fin M₁, (if a = s k then 1 else 0) * (-1 : A) ^ ((k : ℕ) + 1) *
                ghostWick P (ghostCProd (s' c d ∘ k.succ.succ.succAbove) *
                  ghostCBarProd t)) := by
            intro a
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · congr 1
              · have h1 : (∑ b : Fin m, P a b * (-(P⁻¹) b c *
                    ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) d s) *
                      ghostCBarProd t))) =
                    -(∑ b : Fin m, P a b * (P⁻¹) b c) *
                    ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) d s) *
                      ghostCBarProd t) := by
                  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl fun b _ ↦ by ring
                rw [h1, hP_cancel a c]
              · have h2 : (∑ b : Fin m, P a b * ((P⁻¹) b d *
                    ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) c s) *
                      ghostCBarProd t))) =
                    (∑ b : Fin m, P a b * (P⁻¹) b d) *
                    ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) c s) *
                      ghostCBarProd t) := by
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun b _ ↦ by ring
                rw [h2, hP_cancel a d]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have h3 : (∑ b : Fin m, P a b * ((-1 : A) ^ ((k : ℕ) + 1) * (P⁻¹) b (s k) *
                  ghostWick P (ghostCProd (s' c d ∘ k.succ.succ.succAbove) *
                    ghostCBarProd t))) =
                  (∑ b : Fin m, P a b * (P⁻¹) b (s k)) * (-1 : A) ^ ((k : ℕ) + 1) *
                  ghostWick P (ghostCProd (s' c d ∘ k.succ.succ.succAbove) *
                    ghostCBarProd t) := by
                rw [Finset.sum_mul, Finset.sum_mul]
                exact Finset.sum_congr rfl fun b _ ↦ by ring
              rw [h3, hP_cancel a (s k)]
          rw [Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum, hb_eval a]]
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · congr 1
            · simp [neg_mul]
            · simp
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [mul_assoc]
        rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ hinner_ab c d]
        simp only [Finset.sum_add_distrib]
        have hzero1 : (∑ c : Fin m, ∑ d : Fin m, -fStruct c d c *
            ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) d s) * ghostCBarProd t)) =
            0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          rw [← Finset.sum_mul]
          have htr : (∑ c : Fin m, -fStruct c d c) = 0 := by
            rw [Finset.sum_neg_distrib, (isUnimodularLieStructure_iff.mp hLie).2.2 d, neg_zero]
          rw [htr, zero_mul]
        have hzero2 : (∑ c : Fin m, ∑ d : Fin m, fStruct c d d *
            ghostWick P (ghostCProd (Fin.cons (α := fun _ ↦ Fin m) c s) * ghostCBarProd t)) =
            0 := by
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          rw [← Finset.sum_mul, unimodular_trace_right hLie c, zero_mul]
        rw [hzero1, hzero2, add_zero, zero_add]
        conv_lhs =>
          arg 2; ext c
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hrhs_simp]
      cases M₁ with
      | zero =>
        simp [ghostCProd_zero]
      | succ N =>
        have hsubk : ∀ (c d : Fin m) (k : Fin (N + 1)),
            (ghostCProd (s' c d ∘ k.succ.succ.succAbove) : GhostAlgebra A m) =
              ghostC c * ghostC d * ghostCProd (s ∘ k.succAbove) := by
          intro c d k
          rw [ghostCProd_succ, ghostCProd_succ, mul_assoc]
          have h0 : k.succ.succ.succAbove 0 = 0 := by ext; simp [Fin.succAbove]
          have h1 : ((s' c d ∘ k.succ.succ.succAbove) ∘ Fin.succ) 0 = d := by
            simp only [Function.comp_apply, Fin.succ_succAbove_succ]
            have h0' : k.succ.succAbove 0 = 0 := by ext; simp [Fin.succAbove]
            rw [h0']
            rfl
          have h2 : (((s' c d ∘ k.succ.succ.succAbove) ∘ Fin.succ) ∘ Fin.succ) =
              s ∘ k.succAbove := by
            ext x
            simp only [Function.comp_apply]
            rw [Fin.succ_succAbove_succ, Fin.succ_succAbove_succ]
            rfl
          simp only [Function.comp_apply, h0]
          change ghostC (s' c d 0) *
              (ghostC (((s' c d ∘ k.succ.succ.succAbove) ∘ Fin.succ) 0) *
                ghostCProd (((s' c d ∘ k.succ.succ.succAbove) ∘ Fin.succ) ∘ Fin.succ)) = _
          rw [h1, h2]
          rfl
        conv_rhs =>
          arg 2; arg 2; ext k; arg 2; ext c; arg 2; ext d
          rw [hsubk c d k]
        have hlhs_eval :
            (∑ a : Fin m, ghostWick P
              ((-halfCoeff A • ∑ c : Fin m, ∑ d : Fin m, fStruct c d a • (ghostC c * ghostC d)) *
                ghostContractC a (ghostCProd s * ghostCBarProd t))) =
            halfCoeff A * ∑ k : Fin (N + 1), ∑ c : Fin m, ∑ d : Fin m,
              fStruct c d (s k) * (-1 : A) ^ ((k : ℕ) + 1) *
                ghostWick P
                  ((ghostC c * ghostC d * ghostCProd (s ∘ k.succAbove)) * ghostCBarProd t) := by
          have ha_step : ∀ a : Fin m,
              ghostContractC a (ghostCProd s * ghostCBarProd t : GhostAlgebra A m) =
                ∑ k : Fin (N + 1),
                  if s k = a then
                    (-1 : A) ^ (k : ℕ) •
                      (ghostCProd (s ∘ k.succAbove) * ghostCBarProd t : GhostAlgebra A m)
                  else 0 := by
            intro a
            rw [ghostContractC_mul, ghostContractC_ghostCBarProd, mul_zero, add_zero,
              ghostContractC_ghostCProd, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> simp
          rw [Finset.sum_congr rfl fun a _ ↦ by rw [ha_step a]]
          conv_lhs => simp only [Finset.mul_sum, map_sum, neg_smul, neg_mul, map_neg]
          rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single (s k)]
          · simp only [↓reduceIte, smul_mul_assoc, mul_smul_comm, map_smul, Finset.sum_mul,
              map_sum, smul_eq_mul, Finset.mul_sum]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [← mul_assoc (ghostC c * ghostC d), pow_succ]
            ring
          · intro a _ hne
            have hsk_ne : s k ≠ a := Ne.symm hne
            simp [hsk_ne]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
        rw [hlhs_eval]
    · have hrhs0 :
          (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
            ghostWick P (((fStruct c d a * P a b) • (ghostC c * ghostC d * ghostCBar b)) *
              (ghostCProd s * ghostCBarProd t))) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        let s' : Fin (M₁ + 2) → Fin m :=
          Fin.cons (α := fun _ ↦ Fin m) c (Fin.cons (α := fun _ ↦ Fin m) d s)
        let t' : Fin (M₂ + 1) → Fin m := Fin.cons (α := fun _ ↦ Fin m) b t
        have hord : ((ghostC c * ghostC d * ghostCBar b) * (ghostCProd s * ghostCBarProd t) :
            GhostAlgebra A m) =
            (-1 : A) ^ M₁ • (ghostCProd s' * ghostCBarProd t') := by
          calc ((ghostC c * ghostC d * ghostCBar b) * (ghostCProd s * ghostCBarProd t) :
                GhostAlgebra A m)
              = ghostC c * (ghostC d * ((ghostCBar b * ghostCProd s) * ghostCBarProd t)) := by
                simp only [mul_assoc]
            _ = (-1 : A) ^ M₁ •
                  (ghostC c * (ghostC d * (ghostCProd s * (ghostCBar b * ghostCBarProd t)))) := by
                rw [ghostCBar_mul_ghostCProd b s, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
                  mul_assoc]
            _ = (-1 : A) ^ M₁ • (ghostCProd s' * ghostCBarProd t') := by
                dsimp only [s', t']
                rw [ghostCProd_cons, ghostCProd_cons, ghostCBarProd_cons]
                simp only [mul_assoc]
        have hne2 : M₁ + 2 ≠ M₂ + 1 := fun heq ↦ hM (by omega)
        rw [smul_mul_assoc, map_smul, hord, map_smul,
          ghostWick_ghostCProd_mul_ghostCBarProd_of_ne P hne2, smul_zero, smul_zero]
      rw [hrhs0, mul_zero]
      cases M₁ with
      | zero =>
        simp [ghostCProd_zero]
      | succ N =>
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [ghostContractC_mul, ghostContractC_ghostCBarProd, mul_zero, add_zero,
          ghostContractC_ghostCProd, Finset.sum_mul, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hsk
        · simp only [neg_smul, neg_mul, smul_mul_assoc, mul_smul_comm, map_neg, map_smul,
            Finset.sum_mul, map_sum, smul_eq_mul]
          have hinner0 : (∑ c : Fin m, ∑ d : Fin m,
              fStruct c d a * ghostWick P
                ((ghostC c * ghostC d) * (ghostCProd (s ∘ k.succAbove) * ghostCBarProd t))) =
              0 := by
            refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
            let s'' : Fin (N + 2) → Fin m :=
              Fin.cons (α := fun _ ↦ Fin m) c
                (Fin.cons (α := fun _ ↦ Fin m) d (s ∘ k.succAbove))
            have hprod : ((ghostC c * ghostC d) *
                (ghostCProd (s ∘ k.succAbove) * ghostCBarProd t) : GhostAlgebra A m) =
                ghostCProd s'' * ghostCBarProd t := by
              dsimp only [s'']
              rw [ghostCProd_cons, ghostCProd_cons]
              simp only [mul_assoc]
            have hne' : N + 2 ≠ M₂ := fun heq ↦ hM (by omega)
            rw [hprod, ghostWick_ghostCProd_mul_ghostCBarProd_of_ne P hne', mul_zero]
          rw [hinner0]
          ring
        · simp
  · simp
  · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
  · intro r x _ hx; rw [map_smul, map_smul, hx]

/-- **Proposition 4.11** (`identityofQ_C`): For symmetric invertible $B$, invertible $P$,
unimodular Lie structure constants $f_{cd}^a$, pure-bosonic vector fields $D_a^j$, any invariant
density $\rho$, and any $\theta \in R$,
$$\left\langle \left(\left(-\frac{1}{ih} \sum_{i, j, a} B_{ij} X^i c^a D_a^j
  - \frac{1}{2} \sum_{a, b, c, d} f_{cd}^a c^c c^d P_a^b \bar{c}_b\right)\theta
  + Q_C(\theta)\right)\rho \right\rangle_{B, P} = 0.$$ -/
theorem wickExpectation_brstQC_ward
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    {fStruct : Fin m → Fin m → Fin m → A} (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m} (hD : ∀ a j, IsPureBosonic (D a j))
    {ρ : FormalBRSTSeries A n m} (hρ : IsInvariantDensity D ρ) (θ : FormalBRSTSeries A n m) :
    wickExpectation B P
      (((-(invIH : FormalBRSTSeries A n m) *
          ∑ i : Fin (n + m), ∑ j : Fin (n + m), ∑ a : Fin m,
            ofCoeff (B i j) * varX i * varC a * D a j
        - halfSeries *
          ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
            ofCoeff (fStruct c d a * P a b) * varC c * varC d * varCBar b) * θ +
        brstQC fStruct D θ) * ρ) = 0 := by
  have hD_even : ∀ a j, D a j ∈ paritySubmodule 0 := fun a j ↦
    isPureBosonic_mem_paritySubmodule_zero (hD a j)
  let W₁ : FormalBRSTSeries A n m :=
    -(invIH : FormalBRSTSeries A n m) *
      ∑ i : Fin (n + m), ∑ j : Fin (n + m), ∑ a : Fin m,
        ofCoeff (B i j) * varX i * varC a * D a j
  let W₂ : FormalBRSTSeries A n m :=
    halfSeries *
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        ofCoeff (fStruct c d a * P a b) * varC c * varC d * varCBar b
  let L : FormalBRSTSeries A n m →+ FormalBRSTSeries A n m :=
    { toFun := fun r ↦ ((W₁ - W₂) * r + brstQC fStruct D r) * ρ
      map_zero' := by simp
      map_add' := fun r₁ r₂ ↦ by
        rw [mul_add, map_add]
        simp only [add_mul]
        abel }
  obtain ⟨sQC, hsQC⟩ := exists_filtration_shift_brstQC fStruct D
  let dW : ℤ := min (minDeg (W₁ - W₂)) (-sQC)
  let sTot : ℤ := -(dW + minDeg ρ)
  refine wickExpectation_eq_zero_of_monomial B P L sTot
    (fun l {r} hr ↦ ?_) (fun idx u ↦ ?_) θ
  · dsimp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have h1 : (W₁ - W₂) * r ∈ filtrationSubmodule (dW + l) :=
      filtrationSubmodule_antitone (by omega)
        (mul_mem_filtrationSubmodule (self_mem_filtrationSubmodule_minDeg (W₁ - W₂)) hr)
    have h2 : brstQC fStruct D r ∈ filtrationSubmodule (dW + l) :=
      filtrationSubmodule_antitone (by omega) (hsQC l hr)
    have hsum := mul_mem_filtrationSubmodule ((filtrationSubmodule (dW + l)).add_mem h1 h2)
      (self_mem_filtrationSubmodule_minDeg ρ)
    exact filtrationSubmodule_antitone (by omega) hsum
  · dsimp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    let g : FormalBRSTSeries A n m := monomial idx 1
    have hmon : (monomial idx u : FormalBRSTSeries A n m) = g * ofGhost u := by
      dsimp only [g]
      rw [ofGhost_def, monomial_mul_monomial, one_mul]
      congr 1; ext <;> simp
    have hg_bos : IsPureBosonic g := by
      rw [isPureBosonic_iff]
      intro j
      by_cases h : j = idx
      · subst h; exact ⟨1, by simp [g]⟩
      · exact ⟨0, by simp [g, monomial_coeff_of_ne h]⟩
    have hg_even : g ∈ paritySubmodule 0 := isPureBosonic_mem_paritySubmodule_zero hg_bos
    have hρ_bos : IsPureBosonic ρ :=
      (isFormalPowerSeriesInX_iff.mp (isInvariantDensity_iff.mp hρ).1).1
    have hρ_even : ρ ∈ paritySubmodule 0 := isPureBosonic_mem_paritySubmodule_zero hρ_bos
    rw [hmon, brstQC_mul fStruct hD_even g (ofGhost u),
      seriesInvolute_eq_self_of_mem_paritySubmodule_zero hg_even,
      brstQC_of_isPureBosonic fStruct D hg_bos]
    have hsplit_all :
        (((W₁ - W₂) * (g * ofGhost u) +
          ((∑ a : Fin m, ∑ k : Fin (n + m), varC a * D a k * partialX k g) * ofGhost u +
            g * brstQC fStruct D (ofGhost u))) * ρ) =
        (W₁ * (g * ofGhost u) * ρ +
          ∑ a : Fin m, ∑ j : Fin (n + m), D a j * partialX j (varC a * (g * ofGhost u)) * ρ) +
        ((g * ρ) * brstQC fStruct D (ofGhost u) - W₂ * (g * ofGhost u) * ρ) := by
      have hp1 : (∑ a : Fin m, ∑ k : Fin (n + m), varC a * D a k * partialX k g) * ofGhost u * ρ =
          ∑ a : Fin m, ∑ j : Fin (n + m), D a j * partialX j (varC a * (g * ofGhost u)) * ρ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hp_cgu : partialX j (varC a * (g * ofGhost u)) =
            varC a * partialX j g * ofGhost u := by
          rw [partialX_mul, partialX_varC, zero_mul, zero_add, partialX_mul, partialX_ofGhost,
            mul_zero, add_zero, mul_assoc]
        rw [hp_cgu]
        have hcommD : Commute (D a j) (varC a) :=
          commute_of_mem_paritySubmodule_zero (hD_even a j) (varC a)
        calc varC a * D a j * partialX j g * ofGhost u * ρ
            = (varC a * D a j) * (partialX j g * ofGhost u) * ρ := by simp only [mul_assoc]
          _ = (D a j * varC a) * (partialX j g * ofGhost u) * ρ := by rw [hcommD.symm.eq]
          _ = D a j * (varC a * partialX j g * ofGhost u) * ρ := by simp only [mul_assoc]
      have hp2 : g * brstQC fStruct D (ofGhost u) * ρ = (g * ρ) * brstQC fStruct D (ofGhost u) := by
        have hcρ : Commute ρ (brstQC fStruct D (ofGhost u)) :=
          commute_of_mem_paritySubmodule_zero hρ_even _
        rw [mul_assoc g, hcρ.symm.eq, ← mul_assoc]
      rw [sub_mul, add_mul, add_mul, sub_mul, hp1, hp2]
      abel
    rw [hsplit_all, map_add]
    have hfirst_zero :
        wickExpectation B P
          (W₁ * (g * ofGhost u) * ρ +
            ∑ a : Fin m, ∑ j : Fin (n + m), D a j * partialX j (varC a * (g * ofGhost u)) * ρ) =
        0 := by
      rw [map_add, map_sum]
      have hibp : ∀ a : Fin m,
          wickExpectation B P
            (∑ j : Fin (n + m), D a j * partialX j (varC a * (g * ofGhost u)) * ρ) =
          wickExpectation B P
            ((invIH : FormalBRSTSeries A n m) *
              ∑ i : Fin (n + m), ∑ j : Fin (n + m),
                ofCoeff (B i j) * varX i * D a j * (varC a * (g * ofGhost u)) * ρ) := fun a ↦
        wickExpectation_invariantDensity_ibp hB hBdet P hD_even hρ a (varC a * (g * ofGhost u))
      rw [Finset.sum_congr rfl fun a _ ↦ hibp a, ← map_sum, ← map_add]
      have hcancel :
          W₁ * (g * ofGhost u) * ρ +
            ∑ a : Fin m, (invIH : FormalBRSTSeries A n m) *
              ∑ i : Fin (n + m), ∑ j : Fin (n + m),
                ofCoeff (B i j) * varX i * D a j * (varC a * (g * ofGhost u)) * ρ = 0 := by
        have hW₁_expand :
            W₁ * (g * ofGhost u) * ρ =
              -(invIH * ∑ i : Fin (n + m), ∑ j : Fin (n + m), ∑ a : Fin m,
                ofCoeff (B i j) * varX i * varC a * D a j * (g * ofGhost u) * ρ) := by
          dsimp only [W₁]
          rw [neg_mul, neg_mul, neg_mul]
          congr 1
          rw [mul_assoc (invIH : FormalBRSTSeries A n m),
            mul_assoc (invIH : FormalBRSTSeries A n m)]
          congr 1
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
        have hmul_sum_invIH :
            (∑ a : Fin m, (invIH : FormalBRSTSeries A n m) *
              ∑ i : Fin (n + m), ∑ j : Fin (n + m),
                ofCoeff (B i j) * varX i * D a j * (varC a * (g * ofGhost u)) * ρ) =
            invIH * ∑ a : Fin m, ∑ i : Fin (n + m), ∑ j : Fin (n + m),
              ofCoeff (B i j) * varX i * D a j * (varC a * (g * ofGhost u)) * ρ :=
          (Finset.mul_sum Finset.univ _ (invIH : FormalBRSTSeries A n m)).symm
        rw [hW₁_expand, hmul_sum_invIH, neg_add_eq_zero]
        congr 1
        let G : Fin (n + m) → Fin (n + m) → Fin m → FormalBRSTSeries A n m := fun i j a ↦
          ofCoeff (B i j) * varX i * D a j * (varC a * (g * ofGhost u)) * ρ
        have hlhs_G :
            (∑ i : Fin (n + m), ∑ j : Fin (n + m), ∑ a : Fin m,
              ofCoeff (B i j) * varX i * varC a * D a j * (g * ofGhost u) * ρ) =
            ∑ i : Fin (n + m), ∑ j : Fin (n + m), ∑ a : Fin m, G i j a := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [G]
          have hcommD : Commute (D a j) (varC a) :=
            commute_of_mem_paritySubmodule_zero (hD_even a j) (varC a)
          calc ofCoeff (B i j) * varX i * varC a * D a j * (g * ofGhost u) * ρ
              = ofCoeff (B i j) * varX i * (varC a * D a j) * (g * ofGhost u) * ρ := by
                  simp only [mul_assoc]
            _ = ofCoeff (B i j) * varX i * (D a j * varC a) * (g * ofGhost u) * ρ := by
                  rw [hcommD.symm.eq]
            _ = ofCoeff (B i j) * varX i * D a j * (varC a * (g * ofGhost u)) * ρ := by
                  simp only [mul_assoc]
        rw [hlhs_G]
        calc (∑ i : Fin (n + m), ∑ j : Fin (n + m), ∑ a : Fin m, G i j a)
            = ∑ i : Fin (n + m), ∑ a : Fin m, ∑ j : Fin (n + m), G i j a :=
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ a : Fin m, ∑ i : Fin (n + m), ∑ j : Fin (n + m), G i j a := Finset.sum_comm
      rw [hcancel, map_zero]
    have hsecond_zero :
        wickExpectation B P ((g * ρ) * brstQC fStruct D (ofGhost u) - W₂ * (g * ofGhost u) * ρ) =
        0 := by
      rw [map_sub, sub_eq_zero]
      have hgρ_bos : IsPureBosonic (g * ρ) := isPureBosonic_mul hg_bos hρ_bos
      have hqc_ghost : ∃ v : GhostAlgebra A m, brstQC fStruct D (ofGhost u) = ofGhost v :=
        ⟨_, brstQC_ofGhost fStruct D u⟩
      obtain ⟨v, hv⟩ := hqc_ghost
      have hw2_ghost : ∃ w : GhostAlgebra A m, W₂ * ofGhost u = ofGhost w := by
        dsimp only [W₂]
        refine ⟨(halfCoeff A • ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
          (fStruct c d a * P a b) • (ghostC c * ghostC d * ghostCBar b)) * u, ?_⟩
        rw [← ofGhost_mul]
        congr 1
        rw [halfSeries_def, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def, ofGhost_smul]
        congr 1
        rw [ofGhost_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [ofGhost_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [ofGhost_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [ofGhost_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [ofGhost_smul, ← ofGhost_mul, ← ofGhost_mul, ← varC_def, ← varC_def, ← varCBar_def,
          Algebra.smul_def, algebraMap_eq_ofCoeff]
        simp only [mul_assoc]
      obtain ⟨w, hw⟩ := hw2_ghost
      have hW2_reord : W₂ * (g * ofGhost u) * ρ = (g * ρ) * ofGhost w := by
        have hcg : Commute g W₂ := commute_of_mem_paritySubmodule_zero hg_even W₂
        have hcρ : Commute ρ (ofGhost w) := commute_of_mem_paritySubmodule_zero hρ_even (ofGhost w)
        calc W₂ * (g * ofGhost u) * ρ
            = (W₂ * g) * ofGhost u * ρ := by rw [← mul_assoc W₂ g]
          _ = (g * W₂) * ofGhost u * ρ := by rw [hcg.symm.eq]
          _ = g * (W₂ * ofGhost u) * ρ := by rw [mul_assoc g W₂]
          _ = g * (ofGhost w * ρ) := by rw [hw, mul_assoc]
          _ = (g * ρ) * ofGhost w := by rw [hcρ.symm.eq, ← mul_assoc]
      rw [hv, hW2_reord, wickExpectation_mul_ofGhost B P hgρ_bos v,
        wickExpectation_mul_ofGhost B P hgρ_bos w, ← hv, ← hw,
        wickExpectation_brstQC_ofGhost B hPdet hLie D u]
    rw [hfirst_zero, hsecond_zero, add_zero]

/-- **Proposition 4.14** (`identityofQ_D`): For invertible $P$, pure-bosonic (even,
ghost-independent) series $M_b$, and any $\theta \in R$,
$$\left\langle -\sum_{a, b = 1}^m c^a M_b P_a^b \theta + Q_D(\theta) \right\rangle_{B, P} = 0.$$ -/
theorem wickExpectation_brstQD_ward
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    {M : Fin m → FormalBRSTSeries A n m} (hM : ∀ b, IsPureBosonic (M b))
    (θ : FormalBRSTSeries A n m) :
    wickExpectation B P
      (-(∑ a : Fin m, ∑ b : Fin m, varC a * M b * ofCoeff (P a b) * θ) + brstQD M θ) = 0 := by
  have hM_even : ∀ b, M b ∈ paritySubmodule 0 := fun b ↦
    isPureBosonic_mem_paritySubmodule_zero (hM b)
  let W : FormalBRSTSeries A n m :=
    ∑ a : Fin m, ∑ b : Fin m, varC a * M b * ofCoeff (P a b)
  have hW_mul : ∀ r : FormalBRSTSeries A n m,
      (∑ a : Fin m, ∑ b : Fin m, varC a * M b * ofCoeff (P a b) * r) = W * r := by
    intro r
    dsimp only [W]
    simp only [Finset.sum_mul]
  rw [hW_mul θ, ← neg_mul W θ]
  let L : FormalBRSTSeries A n m →+ FormalBRSTSeries A n m :=
    { toFun := fun r ↦ -W * r + brstQD M r
      map_zero' := by simp
      map_add' := fun r₁ r₂ ↦ by rw [mul_add, map_add]; abel }
  obtain ⟨sQD, hsQD⟩ := exists_filtration_shift_brstQD M
  let sTot : ℤ := max (-minDeg (-W)) sQD
  refine wickExpectation_eq_zero_of_monomial B P L sTot
    (fun l {r} hr ↦ ?_) (fun idx u ↦ ?_) θ
  · dsimp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    refine (filtrationSubmodule (l - sTot)).add_mem ?_
      (filtrationSubmodule_antitone (by omega) (hsQD l hr))
    have h1 := mul_mem_filtrationSubmodule (self_mem_filtrationSubmodule_minDeg (-W)) hr
    exact filtrationSubmodule_antitone (by omega) h1
  · dsimp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    let g : FormalBRSTSeries A n m := monomial idx 1
    have hmon : (monomial idx u : FormalBRSTSeries A n m) = g * ofGhost u := by
      dsimp only [g]
      rw [ofGhost_def, monomial_mul_monomial, one_mul]
      congr 1; ext <;> simp
    have hg_bos : IsPureBosonic g := by
      rw [isPureBosonic_iff]
      intro j
      by_cases h : j = idx
      · subst h; exact ⟨1, by simp [g]⟩
      · exact ⟨0, by simp [g, monomial_coeff_of_ne h]⟩
    have hg_even : g ∈ paritySubmodule 0 := isPureBosonic_mem_paritySubmodule_zero hg_bos
    rw [hmon, brstQD_mul hM_even g (ofGhost u), brstQD_of_isPureBosonic M hg_bos, zero_mul,
      zero_add, seriesInvolute_eq_self_of_mem_paritySubmodule_zero hg_even, brstQD_apply]
    have hrhs_fact :
        wickExpectation B P (g * ∑ b : Fin m, M b * liftContractCBar b (ofGhost u)) =
          ∑ b : Fin m, wickExpectation B P (g * M b) *
            ofCoeff (ghostWick P (ghostContractCBar b u)) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← mul_assoc, liftContractCBar_def, liftGhostLinear_ofGhost,
        wickExpectation_mul_ofGhost B P (isPureBosonic_mul hg_bos (hM b)),
        wickExpectation_ofGhost]
    have hlhs_fact :
        wickExpectation B P (-W * (g * ofGhost u)) =
          -∑ b : Fin m, wickExpectation B P (g * M b) *
            ofCoeff (∑ a : Fin m, P a b * ghostWick P (ghostC a * u)) := by
      rw [neg_mul, map_neg]
      congr 1
      rw [← hW_mul (g * ofGhost u), Finset.sum_comm, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hb_eq : (∑ a : Fin m, varC a * M b * ofCoeff (P a b) * (g * ofGhost u)) =
          (g * M b) * ofGhost (∑ a : Fin m, P a b • (ghostC a * u)) := by
        rw [ofGhost_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [ofGhost_smul, ← ofGhost_mul, ← varC_def, Algebra.smul_def, algebraMap_eq_ofCoeff]
        have hcM : Commute (M b) (varC a) :=
          commute_of_mem_paritySubmodule_zero (hM_even b) (varC a)
        have hcg1 : Commute g (varC a) := commute_of_mem_paritySubmodule_zero hg_even (varC a)
        have hcg2 : Commute g (M b) := commute_of_mem_paritySubmodule_zero hg_even (M b)
        have hcP1 : Commute (ofCoeff (P a b) : FormalBRSTSeries A n m) g :=
          commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero (P a b)) g
        have hcP2 : Commute (ofCoeff (P a b) : FormalBRSTSeries A n m) (varC a) :=
          commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero (P a b)) (varC a)
        calc varC a * M b * ofCoeff (P a b) * (g * ofGhost u)
            = ((varC a * M b) * ofCoeff (P a b) * g) * ofGhost u := by simp only [mul_assoc]
          _ = (M b * varC a * (ofCoeff (P a b) * g)) * ofGhost u := by
              rw [hcM.symm.eq, mul_assoc (M b * varC a)]
          _ = (M b * varC a * (g * ofCoeff (P a b))) * ofGhost u := by rw [hcP1.eq]
          _ = (M b * (varC a * g) * ofCoeff (P a b)) * ofGhost u := by simp only [mul_assoc]
          _ = (M b * (g * varC a) * ofCoeff (P a b)) * ofGhost u := by rw [hcg1.symm.eq]
          _ = ((M b * g) * (varC a * ofCoeff (P a b))) * ofGhost u := by simp only [mul_assoc]
          _ = ((g * M b) * (ofCoeff (P a b) * varC a)) * ofGhost u := by
              rw [hcg2.symm.eq, hcP2.symm.eq]
          _ = (g * M b) * (ofCoeff (P a b) * (varC a * ofGhost u)) := by simp only [mul_assoc]
      rw [hb_eq, wickExpectation_mul_ofGhost B P (isPureBosonic_mul hg_bos (hM b)),
        wickExpectation_ofGhost, map_sum]
      congr 2
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [map_add, hlhs_fact, hrhs_fact, neg_add_eq_zero]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ghostWick_ghostContractCBar hPdet b u]

end WardIdentities

end Papers.arxiv_2609_05872
