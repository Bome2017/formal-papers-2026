module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov, Aleks Kissinger, "Efficient
   Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus", arXiv:2603.06764,
   https://arxiv.org/abs/2603.06764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06764.ZXCalculus

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graph-Like ZX-Calculus Rewrites: Local Complementation, Pivoting, and Phase Unfusing

Exact scalar-preserving graph-like ZX-calculus rewrite rules used in Section 2.1 and Corollary
`t-count-corollary` of
Fedor Kuyanov and Aleks Kissinger, *Efficient Classical Simulation of Low-Rank-Width Quantum
Circuits Using ZX-Calculus* (`arXiv:2603.06764`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2603_06764.GraphLikeZX.localComplementGraph`,
  `Papers.arxiv_2603_06764.GraphLikeZX.localComplement`: local complementation deleting a
  `±π / 2` Clifford spider (`\cite[Lemma 5.2.9]{kissinger2024pqs}`).
* `Papers.arxiv_2603_06764.GraphLikeZX.pivotGraph`,
  `Papers.arxiv_2603_06764.GraphLikeZX.pivot`: pivoting deleting an adjacent pair of `{0, π}`
  Pauli spiders (`\cite[Lemma 5.2.11]{kissinger2024pqs}`).
* `Papers.arxiv_2603_06764.GraphLikeZX.unfusePhase`: phase unfusing onto a 2-vertex gadget.

## Main results

* `Papers.arxiv_2603_06764.GraphLikeZX.evalUnnorm_localComplement`: exact scalar preservation
  under local complementation.
* `Papers.arxiv_2603_06764.GraphLikeZX.evalUnnorm_pivot`: exact scalar preservation under
  pivoting.
* `Papers.arxiv_2603_06764.GraphLikeZX.evalUnnorm_deleteIsolated`: exact scalar preservation
  when removing an isolated spider.
* `Papers.arxiv_2603_06764.GraphLikeZX.evalUnnorm_unfusePhase`: exact scalar preservation under
  phase unfusing.
-/

public section

namespace Papers.arxiv_2603_06764

open Matrix Complex
open scoped Real

namespace GraphLikeZX

/-- The **local complement** of a simple graph `G` at vertex `u`: edges inside `N(u)` are toggled
and vertex `u` is deleted (living on `{v : V // v ≠ u}`). -/
def localComplementGraph {V : Type*} (G : SimpleGraph V) (u : V) :
    SimpleGraph {v : V // v ≠ u} where
  Adj a b := a ≠ b ∧ (G.Adj a.1 b.1 ↔ ¬ (G.Adj u a.1 ∧ G.Adj u b.1))
  symm := ⟨fun a b => by
    rintro ⟨hne, h⟩
    exact ⟨hne.symm, by rw [G.adj_comm, and_comm]; exact h⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

/-- **Local complementation** (`\cite[Lemma 5.2.9]{kissinger2024pqs}`) removing a vertex `u` with
phase `s · π / 2` (`s ∈ {1, -1}`): deletes `u`, toggles edges inside `N(u)`, and shifts each
neighbor `w ∈ N(u)` by `-s · π / 2`. -/
noncomputable def localComplement {V : Type*} (D : GraphLikeZX V) (u : V) (s : ℝ) :
    GraphLikeZX {v : V // v ≠ u} where
  graph := localComplementGraph D.graph u
  phase v :=
    let _ := Classical.decRel D.graph.Adj
    if D.graph.Adj u v.1 then D.phase v.1 - s * (Real.pi / 2) else D.phase v.1

private lemma prod_bitSign_compl_clique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (x : ι → ZMod 2) :
    (∏ e ∈ (Finset.univ : Finset (Sym2 ι)).filter
        (fun e => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ s),
      Sym2.lift ⟨fun a b => bitSign (x a * x b), fun a b => by dsimp only; rw [mul_comm]⟩ e) =
    (-1 : ℂ) ^ ((s.filter fun v => x v = 1).card.choose 2) := by
  classical
  let A := s.filter fun v => x v = 1
  let f : Sym2 ι → ℂ :=
    Sym2.lift ⟨fun a b => bitSign (x a * x b), fun a b => by dsimp only; rw [mul_comm]⟩
  let E := (Finset.univ : Finset (Sym2 ι)).filter (fun e => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ s)
  let E1 := E.filter (fun e => ∀ v ∈ e, x v = 1)
  have hsplit : (∏ e ∈ E, f e) = ∏ e ∈ E1, (-1 : ℂ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not E (fun e => ∀ v ∈ e, x v = 1)]
    have hnot : (∏ e ∈ E.filter (fun e => ¬ ∀ v ∈ e, x v = 1), f e) = 1 := by
      refine Finset.prod_eq_one fun e he => ?_
      have hne := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ a b =>
        simp only [f, Sym2.lift_mk]
        have hor : x a = 0 ∨ x b = 0 := by
          by_contra h
          push Not at h
          apply hne
          intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · rcases zmod2_eq_zero_or_one (x v) with hv0 | hv1
            · exact absurd hv0 h.1
            · exact hv1
          · rcases zmod2_eq_zero_or_one (x v) with hv0 | hv1
            · exact absurd hv0 h.2
            · exact hv1
        rcases hor with h0 | h0 <;> simp [h0]
    rw [hnot, mul_one]
    refine Finset.prod_congr rfl fun e he => ?_
    have h1 := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ a b =>
      simp only [f, Sym2.lift_mk, h1 a (Sym2.mem_mk_left _ _), h1 b (Sym2.mem_mk_right _ _),
        mul_one, bitSign_one]
  rw [hsplit, Finset.prod_const]
  congr 1
  have hcard : E1.card = (A.powersetCard 2).card := by
    refine Finset.card_bij
      (fun e _ => (Sym2.toFinset e : Finset ι))
      (fun e he => ?_) (fun e₁ he₁ e₂ he₂ h => ?_) (fun t ht => ?_)
    · simp only [Finset.mem_powersetCard, E1, E, Finset.mem_filter, Finset.mem_univ,
        true_and] at he ⊢
      refine ⟨fun v hv => Finset.mem_filter.mpr ⟨he.1.2 v (Sym2.mem_toFinset.mp hv),
        he.2 v (Sym2.mem_toFinset.mp hv)⟩, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by
          intro h; subst h; exact he.1.1 (Sym2.mk_isDiag_iff.mpr rfl)
        simp [Sym2.toFinset_mk_eq, Finset.card_pair hab]
    · induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          have h1 : ({a, b} : Finset ι) = {c, d} := by simpa [Sym2.toFinset_mk_eq] using h
          have ha : a ∈ ({c, d} : Finset ι) := h1 ▸ Finset.mem_insert_self a {b}
          have hb : b ∈ ({c, d} : Finset ι) :=
            h1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          have hne₁ : a ≠ b := by
            simp only [E1, E, Finset.mem_filter] at he₁
            intro heq; subst heq; exact he₁.1.2.1 (Sym2.mk_isDiag_iff.mpr rfl)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hne₁
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne₁
    · obtain ⟨hsub, hcard2⟩ := Finset.mem_powersetCard.mp ht
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard2
      refine ⟨s(a, b), ?_, by simp [Sym2.toFinset_mk_eq]⟩
      have ha := Finset.mem_filter.mp (hsub (Finset.mem_insert_self a {b}))
      have hb := Finset.mem_filter.mp
        (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      simp only [E1, E, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
      refine ⟨⟨hab, fun v hv => by
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact ha.1
          · exact hb.1⟩,
        fun v hv => by
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact ha.2
          · exact hb.2⟩
  rw [hcard, Finset.card_powersetCard]

private lemma lcomp_local_sum (s : ℝ) (hs : s = 1 ∨ s = -1) (k : ℕ) :
    1 + Complex.exp (Complex.I * ((s * (Real.pi / 2) : ℝ) : ℂ)) * (-1 : ℂ) ^ k =
      ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((s * (Real.pi / 4) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((-s * (Real.pi / 2)) : ℝ) : ℂ)) ^ k *
        (-1 : ℂ) ^ (k.choose 2) := by
  have hpi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat]; exact Complex.exp_pi_div_two_mul_I
  have hmpi2 : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
    rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, hpi2, inv_I]
  have hpi4 : ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      1 + Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hmul : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
        rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; norm_num
      simp [this]
    calc ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) + (Real.sqrt 2 / 2 : ℝ) * Complex.I)
        = ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 / 2 : ℝ) +
            ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 / 2 : ℝ) * Complex.I := by ring
      _ = 1 + Complex.I := by rw [hmul]; ring
  have hmpi4 : ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) =
      1 - Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hmul : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
        rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; norm_num
      simp [this]
    calc ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) + -(Real.sqrt 2 / 2 : ℝ) * Complex.I)
        = ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 / 2 : ℝ) -
            ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 / 2 : ℝ) * Complex.I := by ring
      _ = 1 - Complex.I := by rw [hmul]; ring
  have hmod : ∀ m : ℕ, ∃ q r, m = 4 * q + r ∧ r < 4 := fun m =>
    ⟨m / 4, m % 4, (Nat.div_add_mod m 4).symm, Nat.mod_lt m (by norm_num)⟩
  obtain ⟨q, r, rfl, hr⟩ := hmod k
  have hch_step : ∀ m : ℕ, (m + 4).choose 2 % 2 = m.choose 2 % 2 := fun m => by
    have h1 : (m + 4).choose 2 = m.choose 2 + 4 * m + 6 := by
      rw [Nat.choose_two_right, Nat.choose_two_right]
      cases m with
      | zero => norm_num
      | succ n =>
        have hsub1 : n + 1 + 4 - 1 = n + 4 := by omega
        have hsub0 : n + 1 - 1 = n := by omega
        have hmul : (n + 1 + 4) * (n + 4) = (n + 1) * n + 2 * (4 * (n + 1) + 6) := by ring
        rw [hsub1, hsub0, hmul]
        omega
    omega
  have hch : (4 * q + r).choose 2 % 2 = r.choose 2 % 2 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 4 * (q + 1) + r = (4 * q + r) + 4 by omega, hch_step, ih]
  have hpow_neg1 : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := fun a b h => by
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h]
    simp [pow_add, pow_mul]
  have hpowI : ∀ c : ℂ, c ^ 4 = 1 → c ^ (4 * q + r) = c ^ r := fun c hc => by
    rw [pow_add, pow_mul, hc, one_pow, one_mul]
  have hI4 : Complex.I ^ 4 = 1 := by norm_num
  have hmI4 : (-Complex.I) ^ 4 = 1 := by
    rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul]; exact hI4
  have hneg4 : (-1 : ℂ) ^ 4 = 1 := by norm_num
  rw [hpow_neg1 _ _ hch]
  rcases hs with rfl | rfl
  · simp only [one_mul, neg_mul, hpi2, hmpi2, hpi4]
    rw [hpowI _ hneg4, hpowI _ hmI4]
    interval_cases r <;> simp [Nat.choose] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · simp only [neg_mul, one_mul, neg_neg, hpi2, hmpi2, hmpi4]
    rw [hpowI _ hneg4, hpowI _ hI4]
    interval_cases r <;> simp [Nat.choose] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **Exact local complementation identity** (`\cite[Lemma 5.2.9]{kissinger2024pqs}`):
if vertex `u` has phase `α_u = s · π / 2` (`s ∈ {1, -1}` modulo `2π`, expressed via
`e^{i α_u} = e^{i s π / 2}`), then deleting `u` via `localComplement` preserves `evalUnnorm`
up to the explicit nonzero scalar `√2 · e^{i s π / 4}`. -/
theorem evalUnnorm_localComplement {V : Type*} [Fintype V] [DecidableEq V]
    (D : GraphLikeZX V) (u : V) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hphase : Complex.exp (Complex.I * (D.phase u : ℂ)) =
      Complex.exp (Complex.I * ((s * (Real.pi / 2) : ℝ) : ℂ))) :
    D.evalUnnorm =
      ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((s * (Real.pi / 4) : ℝ) : ℂ)) *
        (D.localComplement u s).evalUnnorm := by
  classical
  let V' := {v : V // v ≠ u}
  let eSplit : (V → ZMod 2) ≃ (V' → ZMod 2) × ZMod 2 :=
    { toFun := fun x => (fun v => x v.1, x u)
      invFun := fun p v => if h : v = u then p.2 else p.1 ⟨v, h⟩
      left_inv := fun x => by ext v; by_cases h : v = u <;> simp [h]
      right_inv := fun ⟨y, b⟩ => by
        ext v
        · simp [v.2]
        · simp }
  rw [evalUnnorm_eq_sum, evalUnnorm_eq_sum]
  rw [← Fintype.sum_equiv eSplit.symm _ (fun x => D.subdiagramWeight Finset.univ x) (fun _ => rfl),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  let S' : Finset V := Finset.univ.erase u
  have hdisj : Disjoint ({u} : Finset V) S' :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u _)
  have hunion : ({u} : Finset V) ∪ S' = Finset.univ := Finset.insert_erase (Finset.mem_univ u)
  have hterm : ∀ b : ZMod 2,
      D.subdiagramWeight Finset.univ (eSplit.symm (y, b)) =
        D.subdiagramWeight S' (eSplit.symm (y, 0)) *
          phaseFactor (D.phase u) b *
          bitSign (b * ∑ v : V', if D.graph.Adj u v.1 then y v else 0) := fun b => by
    rw [← hunion, D.subdiagramWeight_union_disjoint hdisj]
    have hS'_eq : D.subdiagramWeight S' (eSplit.symm (y, b)) =
        D.subdiagramWeight S' (eSplit.symm (y, 0)) :=
      D.subdiagramWeight_congr S' fun v hv => by
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        simp [eSplit, hvu]
    have hu_eq : D.subdiagramWeight {u} (eSplit.symm (y, b)) = phaseFactor (D.phase u) b := by
      rw [subdiagramWeight_eq, edgePhase_eq]
      have hemp : D.graph.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ ({u} : Finset V)) = ∅ := by
        ext e
        induction e using Sym2.ind with
        | _ a c =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            Sym2.mem_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          intro hadj hall
          exact hadj.ne ((hall a (Or.inl rfl)).trans (hall c (Or.inr rfl)).symm)
      rw [hemp, Finset.prod_empty, Finset.prod_singleton, mul_one]
      simp [eSplit]
    have hcross :
        (∑ a : {v // v ∈ ({u} : Finset V)}, ∑ w : {v // v ∈ S'},
          eSplit.symm (y, b) a.1 * biadjMatrix D.graph {u} S' a w * eSplit.symm (y, b) w.1) =
        b * ∑ v : V', if D.graph.Adj u v.1 then y v else 0 := by
      let eU : {v // v ∈ ({u} : Finset V)} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨u, Finset.mem_singleton_self u⟩
          left_inv := fun ⟨v, hv⟩ => Subtype.ext (Finset.mem_singleton.mp hv).symm
          right_inv := fun _ => rfl }
      let eS' : {v // v ∈ S'} ≃ V' :=
        { toFun := fun w => ⟨w.1, (Finset.mem_erase.mp w.2).1⟩
          invFun := fun v => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_equiv eU.symm _ _ (fun _ => rfl), Finset.univ_unique, Finset.sum_singleton,
        ← Fintype.sum_equiv eS'.symm _ _ (fun _ => rfl), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [eU, eS', Equiv.coe_fn_symm_mk, eSplit, ↓reduceDIte, v.2, biadjMatrix_apply]
      split_ifs <;> simp
    rw [hS'_eq, hu_eq, hcross]
    ring
  simp_rw [hterm]
  have hsum2 : ∀ f : ZMod 2 → ℂ, (∑ b : ZMod 2, f b) = f 0 + f 1 := sum_zmod2
  rw [hsum2]
  simp only [phaseFactor_zero, phaseFactor_one, zero_mul, bitSign_zero, one_mul, mul_one, hphase]
  let N_u : Finset V' := Finset.univ.filter fun v => D.graph.Adj u v.1
  let k : ℕ := (N_u.filter fun v => y v = 1).card
  have hsum_eq : (∑ v : V', if D.graph.Adj u v.1 then y v else 0) = (k : ZMod 2) := by
    have h1 : (∑ v : V', if D.graph.Adj u v.1 then y v else 0) = ∑ v ∈ N_u, y v := by
      rw [← Finset.sum_filter]
    rw [h1]
    have h2 : (∑ v ∈ N_u, y v) = ∑ v ∈ N_u.filter (fun v => y v = 1), (1 : ZMod 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not N_u (fun v => y v = 1)]
      have h0 : (∑ v ∈ N_u.filter (fun v => ¬ y v = 1), y v) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hne := (Finset.mem_filter.mp hv).2
        rcases zmod2_eq_zero_or_one (y v) with hy | hy <;> simp_all
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
    rw [h2, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hbit_k : bitSign (k : ZMod 2) = (-1 : ℂ) ^ k := by
    have := phaseFactor_natMul_pi k 1
    rw [mul_one, phaseFactor_one] at this
    rw [← this, Complex.ofReal_mul, Complex.ofReal_natCast,
      show Complex.I * ((k : ℂ) * (Real.pi : ℂ)) = (k : ℂ) * (Real.pi * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hsum_eq, hbit_k]
  have hlhs :
      D.subdiagramWeight S' (eSplit.symm (y, 0)) +
        D.subdiagramWeight S' (eSplit.symm (y, 0)) *
          Complex.exp (Complex.I * ((s * (Real.pi / 2) : ℝ) : ℂ)) * (-1 : ℂ) ^ k =
      D.subdiagramWeight S' (eSplit.symm (y, 0)) *
        (1 + Complex.exp (Complex.I * ((s * (Real.pi / 2) : ℝ) : ℂ)) * (-1 : ℂ) ^ k) := by ring
  rw [hlhs, lcomp_local_sum s hs k]
  have hphase_prod :
      (∏ v : V', phaseFactor ((D.localComplement u s).phase v) (y v)) =
        (∏ v ∈ S', phaseFactor (D.phase v) (eSplit.symm (y, 0) v)) *
          Complex.exp (Complex.I * (((-s * (Real.pi / 2)) : ℝ) : ℂ)) ^ k := by
    let eS' : V' ≃ {v // v ∈ S'} :=
      { toFun := fun v => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩
        invFun := fun w => ⟨w.1, (Finset.mem_erase.mp w.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hS'_prod : (∏ v ∈ S', phaseFactor (D.phase v) (eSplit.symm (y, 0) v)) =
        ∏ v : V', phaseFactor (D.phase v.1) (y v) := by
      rw [← Finset.prod_coe_sort S', ← Fintype.prod_equiv eS'
        (fun v => phaseFactor (D.phase v.1) (y v))
        (fun w => phaseFactor (D.phase w.1) (eSplit.symm (y, 0) w.1))]
      intro v; simp [eS', eSplit, v.2]
    rw [hS'_prod]
    have hshift : ∀ v : V',
        phaseFactor ((D.localComplement u s).phase v) (y v) =
          phaseFactor (D.phase v.1) (y v) *
            if D.graph.Adj u v.1 ∧ y v = 1
            then Complex.exp (Complex.I * (((-s * (Real.pi / 2)) : ℝ) : ℂ)) else 1 := fun v => by
      simp only [localComplement]
      by_cases hadj : D.graph.Adj u v.1
      · simp only [hadj, ↓reduceIte, true_and]
        rw [show D.phase v.1 - s * (Real.pi / 2) = D.phase v.1 + (-s * (Real.pi / 2)) by ring,
          phaseFactor_add]
        rcases zmod2_eq_zero_or_one (y v) with hy | hy <;> simp [hy]
      · simp [hadj]
    simp_rw [hshift, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun v : V' => D.graph.Adj u v.1 ∧ y v = 1)]
    have h1 : (∏ v ∈ Finset.univ.filter (fun v : V' => ¬ (D.graph.Adj u v.1 ∧ y v = 1)),
        if D.graph.Adj u v.1 ∧ y v = 1
        then Complex.exp (Complex.I * (((-s * (Real.pi / 2)) : ℝ) : ℂ)) else 1) = 1 :=
      Finset.prod_eq_one fun v hv => by simp [(Finset.mem_filter.mp hv).2]
    rw [h1, mul_one]
    have h2 : (Finset.univ.filter (fun v : V' => D.graph.Adj u v.1 ∧ y v = 1)) =
        N_u.filter (fun v => y v = 1) := by
      ext v; simp [N_u]
    calc (∏ v ∈ Finset.univ.filter (fun v : V' => D.graph.Adj u v.1 ∧ y v = 1),
            if D.graph.Adj u v.1 ∧ y v = 1
            then Complex.exp (Complex.I * (((-s * (Real.pi / 2)) : ℝ) : ℂ)) else 1)
        = ∏ _v ∈ N_u.filter (fun v => y v = 1),
            Complex.exp (Complex.I * (((-s * (Real.pi / 2)) : ℝ) : ℂ)) :=
          Finset.prod_congr h2 fun v hv => by
            have h := Finset.mem_filter.mp hv
            simp [(Finset.mem_filter.mp h.1).2, h.2]
      _ = Complex.exp (Complex.I * (((-s * (Real.pi / 2)) : ℝ) : ℂ)) ^ k :=
          Finset.prod_const _
  have hedge_prod :
      edgePhase (D.localComplement u s).graph Finset.univ y =
        edgePhase D.graph S' (eSplit.symm (y, 0)) * (-1 : ℂ) ^ (k.choose 2) := by
    rw [← prod_bitSign_compl_clique N_u y]
    let g_orig : Sym2 V' → ℂ := fun e =>
      if e ∈ (D.graph.induce {v : V | v ≠ u}).edgeFinset
      then Sym2.lift ⟨fun a b => bitSign (y a * y b), fun a b => by dsimp only; rw [mul_comm]⟩ e
      else 1
    let g_toggle : Sym2 V' → ℂ := fun e =>
      if ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ N_u
      then Sym2.lift ⟨fun a b => bitSign (y a * y b), fun a b => by dsimp only; rw [mul_comm]⟩ e
      else 1
    let g_new : Sym2 V' → ℂ := fun e =>
      if e ∈ (localComplementGraph D.graph u).edgeFinset
      then Sym2.lift ⟨fun a b => bitSign (y a * y b), fun a b => by dsimp only; rw [mul_comm]⟩ e
      else 1
    have hpoint : ∀ e : Sym2 V', g_new e = g_orig e * g_toggle e := fun e => by
      induction e using Sym2.ind with
      | _ a b =>
        simp only [g_new, g_orig, g_toggle, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.induce_adj, Sym2.mk_isDiag_iff, Sym2.lift_mk, N_u, Finset.mem_filter,
          Finset.mem_univ, true_and, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        simp only [localComplementGraph]
        by_cases hab : a = b
        · subst hab
          simp [SimpleGraph.irrefl]
        · by_cases hadj : D.graph.Adj a.1 b.1 <;>
            by_cases hN : D.graph.Adj u a.1 ∧ D.graph.Adj u b.1 <;>
            simp [hab, hadj, hN, bitSign_mul_self]
    have hprod_new : edgePhase (D.localComplement u s).graph Finset.univ y =
        ∏ e : Sym2 V', g_new e := by
      simp only [localComplement]
      rw [edgePhase_eq]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun e : Sym2 V' => e ∈ (localComplementGraph D.graph u).edgeFinset)]
      have h1 : (∏ e ∈ Finset.univ.filter
          (fun e : Sym2 V' => e ∉ (localComplementGraph D.graph u).edgeFinset), g_new e) = 1 :=
        Finset.prod_eq_one fun e he => by
          have hnot := (Finset.mem_filter.mp he).2
          simp only [g_new, hnot, ↓reduceIte]
      rw [h1, mul_one]
      have hfilt : (localComplementGraph D.graph u).edgeFinset.filter
          (fun e => ∀ v ∈ e, v ∈ (Finset.univ : Finset V')) =
          Finset.univ.filter (fun e => e ∈ (localComplementGraph D.graph u).edgeFinset) := by
        ext e; simp
      rw [hfilt]
      refine Finset.prod_congr rfl fun e he => ?_
      have hmem := (Finset.mem_filter.mp he).2
      simp only [g_new, hmem, ↓reduceIte]
      rfl
    have hprod_toggle :
        (∏ e ∈ (Finset.univ : Finset (Sym2 V')).filter (fun e => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ N_u),
          Sym2.lift ⟨fun a b => bitSign (y a * y b), fun a b => by dsimp only; rw [mul_comm]⟩ e) =
        ∏ e : Sym2 V', g_toggle e := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun e : Sym2 V' => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ N_u)]
      have h1 : (∏ e ∈ Finset.univ.filter
          (fun e : Sym2 V' => ¬ (¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ N_u)), g_toggle e) = 1 :=
        Finset.prod_eq_one fun e he => by
          have hnot := (Finset.mem_filter.mp he).2
          dsimp only [g_toggle]; split_ifs
          rfl
      rw [h1, mul_one]
      refine Finset.prod_congr rfl fun e he => ?_
      have hmem := (Finset.mem_filter.mp he).2
      dsimp only [g_toggle]; split_ifs
      rfl
    have hprod_orig :
        edgePhase D.graph S' (eSplit.symm (y, 0)) = ∏ e : Sym2 V', g_orig e := by
      rw [edgePhase_eq]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun e : Sym2 V' => e ∈ (D.graph.induce {v : V | v ≠ u}).edgeFinset)]
      have h1 : (∏ e ∈ Finset.univ.filter
          (fun e : Sym2 V' => e ∉ (D.graph.induce {v : V | v ≠ u}).edgeFinset), g_orig e) = 1 :=
        Finset.prod_eq_one fun e he => by
          have hnot := (Finset.mem_filter.mp he).2
          simp only [g_orig, hnot, ↓reduceIte]
      rw [h1, mul_one]
      symm
      refine Finset.prod_bij (fun e _ => Sym2.map Subtype.val e)
        (fun e he => ?_) (fun e₁ _ e₂ _ h => Sym2.map.injective Subtype.val_injective h)
        (fun e he => ?_) (fun e he => ?_)
      · induction e using Sym2.ind with
        | _ a b =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset,
            SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he ⊢
          exact ⟨he, fun v hv => by
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩
            · exact Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩
      · induction e using Sym2.ind with
        | _ a b =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          have ha : a ≠ u := (Finset.mem_erase.mp (he.2 a (Sym2.mem_mk_left _ _))).1
          have hb : b ≠ u := (Finset.mem_erase.mp (he.2 b (Sym2.mem_mk_right _ _))).1
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
          simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, he.1]
      · have hmem := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ a b =>
          dsimp only [g_orig]
          split_ifs
          simp only [Sym2.map_mk, Sym2.lift_mk, eSplit, Equiv.coe_fn_symm_mk, a.2, b.2, ↓reduceDIte]
          rfl
    rw [hprod_new, hprod_orig, hprod_toggle, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => hpoint e
  rw [subdiagramWeight_eq, subdiagramWeight_eq]
  rw [hphase_prod, hedge_prod]
  ring

/-- The **pivot** of a simple graph `G` along an edge `{u, v}` (on `{w : V // w ≠ u ∧ w ≠ v}`):
edges are toggled between `A = N(u) \ (N(v) ∪ {v})`, `B = N(v) \ (N(u) ∪ {u})`, and
`C = N(u) ∩ N(v)`. -/
def pivotGraph {V : Type*} (G : SimpleGraph V) (u v : V) :
    SimpleGraph {w : V // w ≠ u ∧ w ≠ v} where
  Adj p q := p ≠ q ∧
    (G.Adj p.1 q.1 ↔
      ¬ (((G.Adj u p.1 ∧ G.Adj v q.1) ∨ (G.Adj v p.1 ∧ G.Adj u q.1)) ∧
        ¬ (G.Adj u p.1 ∧ G.Adj v p.1 ∧ G.Adj u q.1 ∧ G.Adj v q.1)))
  symm := ⟨fun p q => by
    rintro ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rw [G.adj_comm]
    refine h.trans (not_congr ?_)
    tauto⟩
  loopless := ⟨fun p h => h.1 rfl⟩

/-- **Pivoting** (`\cite[Lemma 5.2.11]{kissinger2024pqs}`) along an adjacent pair `{u, v}` with
Pauli phases `a · π`, `b · π` (`a, b : ZMod 2`): deletes `u` and `v`, toggles edges between
`N(u) \ N(v)`, `N(v) \ N(u)`, and `N(u) ∩ N(v)`, and shifts phases by multiples of `π`. -/
noncomputable def pivot {V : Type*} (D : GraphLikeZX V) (u v : V) (a b : ZMod 2) :
    GraphLikeZX {w : V // w ≠ u ∧ w ≠ v} where
  graph := pivotGraph D.graph u v
  phase w :=
    let _ := Classical.decRel D.graph.Adj
    D.phase w.1 +
      (if D.graph.Adj u w.1 ∧ D.graph.Adj v w.1 then Real.pi else 0) +
      (if D.graph.Adj u w.1 then (b.val : ℝ) * Real.pi else 0) +
      (if D.graph.Adj v w.1 then (a.val : ℝ) * Real.pi else 0)

private lemma zmod2_mul_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → ZMod 2) :
    (∑ p : ι, f p) * (∑ q : ι, g q) =
      (∑ p : ι, f p * g p) +
        ∑ e ∈ (Finset.univ : Finset (Sym2 ι)).filter (fun e => ¬ e.IsDiag),
          Sym2.lift ⟨fun p q => f p * g q + f q * g p, fun p q => by dsimp only; ring⟩ e := by
  classical
  rw [Finset.sum_mul_sum]
  let h : ι × ι → ZMod 2 := fun pq => f pq.1 * g pq.2
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun pq : ι × ι => pq.1 = pq.2)]
  congr 1
  · refine Finset.sum_bij (fun pq _ => pq.1)
      (fun _ _ => Finset.mem_univ _)
      (fun pq₁ hpq₁ pq₂ hpq₂ h => by
        have h1 := (Finset.mem_filter.mp hpq₁).2
        have h2 := (Finset.mem_filter.mp hpq₂).2
        exact Prod.ext h (h1.symm.trans (h.trans h2)))
      (fun p _ => ⟨(p, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun pq hpq => by
        have h1 := (Finset.mem_filter.mp hpq).2
        simp [h1])
  · let mapPair : ι × ι → Sym2 ι := fun pq => s(pq.1, pq.2)
    rw [← Finset.sum_fiberwise_of_maps_to (g := mapPair)
      (t := (Finset.univ : Finset (Sym2 ι)).filter (fun e => ¬ e.IsDiag))
      (fun pq hpq => by
        have hne := (Finset.mem_filter.mp hpq).2
        simp [mapPair, Sym2.mk_isDiag_iff, hne])]
    refine Finset.sum_congr rfl fun e he => ?_
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ p q =>
      have hpq : p ≠ q := by intro heq; subst heq; exact hnd (Sym2.mk_isDiag_iff.mpr rfl)
      have hfib : (Finset.univ.filter (fun x : ι × ι => ¬ x.1 = x.2)).filter
          (fun x => mapPair x = s(p, q)) = {(p, q), (q, p)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapPair, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hpq, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hpq.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfib, Finset.sum_pair (by intro heq; exact hpq (Prod.mk.inj heq).1)]
      simp

/-- **Exact pivoting identity** (`\cite[Lemma 5.2.11]{kissinger2024pqs}`):
for an adjacent pair `u, v` with Pauli phases `e^{i α_u} = (-1)^a`, `e^{i α_v} = (-1)^b`,
pivoting deletes `u` and `v` and preserves `evalUnnorm` up to the explicit nonzero scalar
`2 · (-1)^{a b}`. -/
theorem evalUnnorm_pivot {V : Type*} [Fintype V] [DecidableEq V]
    (D : GraphLikeZX V) {u v : V} (huv : D.graph.Adj u v) (a b : ZMod 2)
    (hpu : Complex.exp (Complex.I * (D.phase u : ℂ)) = bitSign a)
    (hpv : Complex.exp (Complex.I * (D.phase v : ℂ)) = bitSign b) :
    D.evalUnnorm = 2 * bitSign (a * b) * (D.pivot u v a b).evalUnnorm := by
  classical
  have hne_uv : u ≠ v := huv.ne
  let V' := {w : V // w ≠ u ∧ w ≠ v}
  let eSplit : (V → ZMod 2) ≃ (V' → ZMod 2) × (ZMod 2 × ZMod 2) :=
    { toFun := fun x => (fun w => x w.1, (x u, x v))
      invFun := fun p w =>
        if hu : w = u then p.2.1
        else if hv : w = v then p.2.2
        else p.1 ⟨w, hu, hv⟩
      left_inv := fun x => by
        ext w
        by_cases hu : w = u
        · simp [hu]
        · by_cases hv : w = v
          · simp [hv, hne_uv.symm]
          · simp [hu, hv]
      right_inv := fun ⟨y, xu, xv⟩ => by
        ext w
        · simp [w.2.1, w.2.2]
        · simp
        · simp [hne_uv.symm] }
  rw [evalUnnorm_eq_sum, evalUnnorm_eq_sum]
  rw [← Fintype.sum_equiv eSplit.symm _ (fun x => D.subdiagramWeight Finset.univ x) (fun _ => rfl),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  let UV : Finset V := {u, v}
  let S' : Finset V := Finset.univ \ UV
  have hdisj : Disjoint UV S' := Finset.disjoint_sdiff
  have hunion : UV ∪ S' = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ UV)
  let su : ZMod 2 := ∑ w : V', if D.graph.Adj u w.1 then y w else 0
  let sv : ZMod 2 := ∑ w : V', if D.graph.Adj v w.1 then y w else 0
  have hterm : ∀ p : ZMod 2 × ZMod 2,
      D.subdiagramWeight Finset.univ (eSplit.symm (y, p)) =
        D.subdiagramWeight S' (eSplit.symm (y, (0, 0))) *
          bitSign (a * p.1 + b * p.2 + p.1 * p.2 + p.1 * su + p.2 * sv) := fun ⟨xu, xv⟩ => by
    rw [← hunion, D.subdiagramWeight_union_disjoint hdisj]
    have hS'_eq : D.subdiagramWeight S' (eSplit.symm (y, (xu, xv))) =
        D.subdiagramWeight S' (eSplit.symm (y, (0, 0))) :=
      D.subdiagramWeight_congr S' fun w hw => by
        have hnot : w ∉ UV := (Finset.mem_sdiff.mp hw).2
        have hwu : w ≠ u := fun h => hnot (h ▸ Finset.mem_insert_self u {v})
        have hwv : w ≠ v := fun h =>
          hnot (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        simp [eSplit, hwu, hwv]
    have hUV_eq : D.subdiagramWeight UV (eSplit.symm (y, (xu, xv))) =
        bitSign (a * xu + b * xv + xu * xv) := by
      rw [subdiagramWeight_eq, edgePhase_eq]
      rw [Finset.prod_pair hne_uv]
      have hedgeUV : D.graph.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ UV) = {s(u, v)} := by
        ext e
        induction e using Sym2.ind with
        | _ p q =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            Finset.mem_singleton, Sym2.eq_iff, UV, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hpq, hall⟩
            have hp := hall p (Sym2.mem_mk_left _ _)
            have hq := hall q (Sym2.mem_mk_right _ _)
            rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
            · exact absurd rfl hpq.ne
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hpq.ne
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨huv, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp⟩
            · exact ⟨huv.symm, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp⟩
      rw [hedgeUV, Finset.prod_singleton, Sym2.lift_mk]
      dsimp only
      have hxu_val : eSplit.symm (y, (xu, xv)) u = xu := by simp [eSplit]
      have hxv_val : eSplit.symm (y, (xu, xv)) v = xv := by simp [eSplit, hne_uv.symm]
      rw [hxu_val, hxv_val]
      have hp1 : phaseFactor (D.phase u) xu = bitSign (a * xu) := by
        rcases zmod2_eq_zero_or_one xu with rfl | rfl <;> simp [hpu]
      have hp2 : phaseFactor (D.phase v) xv = bitSign (b * xv) := by
        rcases zmod2_eq_zero_or_one xv with rfl | rfl <;> simp [hpv]
      rw [hp1, hp2, bitSign_add, bitSign_add]
    have hcross :
        (∑ c : {w // w ∈ UV}, ∑ w : {w // w ∈ S'},
          eSplit.symm (y, (xu, xv)) c.1 * biadjMatrix D.graph UV S' c w *
            eSplit.symm (y, (xu, xv)) w.1) =
        xu * su + xv * sv := by
      let eUV : {w // w ∈ UV} ≃ Bool :=
        { toFun := fun c => decide (c.1 = v)
          invFun := fun b => if b then ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
            else ⟨u, Finset.mem_insert_self u {v}⟩
          left_inv := fun ⟨w, hw⟩ => by
            rcases Finset.mem_insert.mp hw with rfl | hw
            · simp [hne_uv]
            · simp [Finset.mem_singleton.mp hw]
          right_inv := fun b => by cases b <;> simp [hne_uv] }
      let eS' : {w // w ∈ S'} ≃ V' :=
        { toFun := fun w => ⟨w.1,
            fun h => (Finset.mem_sdiff.mp w.2).2 (h ▸ Finset.mem_insert_self u {v}),
            fun h => (Finset.mem_sdiff.mp w.2).2
              (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
          invFun := fun w => ⟨w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp [UV, w.2.1, w.2.2]⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_equiv eUV.symm _ _ (fun _ => rfl), Fintype.sum_bool, add_comm]
      have hsum_side : ∀ (z : V) (hz : z ∈ UV) (val : ZMod 2),
          eSplit.symm (y, (xu, xv)) z = val →
          (∑ w : {w // w ∈ S'},
            eSplit.symm (y, (xu, xv)) z * biadjMatrix D.graph UV S' ⟨z, hz⟩ w *
              eSplit.symm (y, (xu, xv)) w.1) =
          val * ∑ w : V', if D.graph.Adj z w.1 then y w else 0 := fun z hz val hval => by
        rw [← Fintype.sum_equiv eS'.symm _ _ (fun _ => rfl), Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [eS', Equiv.coe_fn_symm_mk, hval, biadjMatrix_apply, eSplit, w.2.1, w.2.2,
          ↓reduceDIte]
        split_ifs <;> simp
      congr 1
      · exact hsum_side u _ xu (by simp [eSplit])
      · exact hsum_side v _ xv (by simp [eSplit, hne_uv.symm])
    rw [hS'_eq, hUV_eq, hcross]
    calc bitSign (a * xu + b * xv + xu * xv) * D.subdiagramWeight S' (eSplit.symm (y, (0, 0))) *
            bitSign (xu * su + xv * sv)
        = D.subdiagramWeight S' (eSplit.symm (y, (0, 0))) *
            (bitSign (a * xu + b * xv + xu * xv) * bitSign (xu * su + xv * sv)) := by ring
      _ = D.subdiagramWeight S' (eSplit.symm (y, (0, 0))) *
            bitSign (a * xu + b * xv + xu * xv + xu * su + xv * sv) := by
          rw [← bitSign_add]; congr 2; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hsum2 : ∀ f : ZMod 2 → ℂ, (∑ b : ZMod 2, f b) = f 0 + f 1 := sum_zmod2
  have hinner :
      (∑ p : ZMod 2 × ZMod 2,
        bitSign (a * p.1 + b * p.2 + p.1 * p.2 + p.1 * su + p.2 * sv)) =
      2 * bitSign (a * b + a * sv + b * su + su * sv) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hsum2]
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one su with hsu | hsu <;>
      rcases zmod2_eq_zero_or_one sv with hsv | hsv <;>
      simp [hsu, hsv, show (1 : ZMod 2) + 1 = 0 by decide] <;> norm_num
  rw [hinner]
  let fu : V' → ZMod 2 := fun w => if D.graph.Adj u w.1 then y w else 0
  let fv : V' → ZMod 2 := fun w => if D.graph.Adj v w.1 then y w else 0
  have hsu_fv : su * sv = (∑ w : V', fu w * fv w) +
      ∑ e ∈ (Finset.univ : Finset (Sym2 V')).filter (fun e => ¬ e.IsDiag),
        Sym2.lift ⟨fun p q => fu p * fv q + fu q * fv p, fun p q => by dsimp only; ring⟩ e :=
    zmod2_mul_sum_sq fu fv
  have hbit_expand :
      bitSign (a * b + a * sv + b * su + su * sv) =
        bitSign (a * b) *
          (∏ w : V', bitSign ((if D.graph.Adj u w.1 ∧ D.graph.Adj v w.1 then y w else 0) +
            (if D.graph.Adj u w.1 then b * y w else 0) +
            (if D.graph.Adj v w.1 then a * y w else 0))) *
          (∏ e ∈ (Finset.univ : Finset (Sym2 V')).filter (fun e => ¬ e.IsDiag),
            bitSign (Sym2.lift ⟨fun p q => fu p * fv q + fu q * fv p,
              fun p q => by dsimp only; ring⟩ e)) := by
    rw [hsu_fv, show a * b + a * sv + b * su +
        ((∑ w : V', fu w * fv w) +
          ∑ e ∈ (Finset.univ : Finset (Sym2 V')).filter (fun e => ¬ e.IsDiag),
            Sym2.lift ⟨fun p q => fu p * fv q + fu q * fv p, fun p q => by dsimp only; ring⟩ e) =
        a * b + ((∑ w : V', fu w * fv w) + b * su + a * sv) +
          ∑ e ∈ (Finset.univ : Finset (Sym2 V')).filter (fun e => ¬ e.IsDiag),
            Sym2.lift ⟨fun p q => fu p * fv q + fu q * fv p, fun p q => by dsimp only; ring⟩ e by
      ring]
    rw [bitSign_add, bitSign_add, bitSign_sum]
    congr 2
    have hcomb : (∑ w : V', fu w * fv w) + b * su + a * sv =
        ∑ w : V', ((if D.graph.Adj u w.1 ∧ D.graph.Adj v w.1 then y w else 0) +
          (if D.graph.Adj u w.1 then b * y w else 0) +
          (if D.graph.Adj v w.1 then a * y w else 0)) := by
      simp only [su, sv, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rcases zmod2_eq_zero_or_one (y w) with hy | hy <;>
        by_cases h1 : D.graph.Adj u w.1 <;> by_cases h2 : D.graph.Adj v w.1 <;>
        simp [fu, fv, h1, h2, hy]
    rw [hcomb, bitSign_sum]
  rw [hbit_expand]
  have hphase_prod :
      (∏ w : V', phaseFactor ((D.pivot u v a b).phase w) (y w)) =
        (∏ w ∈ S', phaseFactor (D.phase w) (eSplit.symm (y, (0, 0)) w)) *
          ∏ w : V', bitSign ((if D.graph.Adj u w.1 ∧ D.graph.Adj v w.1 then y w else 0) +
            (if D.graph.Adj u w.1 then b * y w else 0) +
            (if D.graph.Adj v w.1 then a * y w else 0)) := by
    let eS' : V' ≃ {w // w ∈ S'} :=
      { toFun := fun w => ⟨w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp [UV, w.2.1, w.2.2]⟩⟩
        invFun := fun w => ⟨w.1,
          fun h => (Finset.mem_sdiff.mp w.2).2 (h ▸ Finset.mem_insert_self u {v}),
          fun h => (Finset.mem_sdiff.mp w.2).2
            (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hS'_prod : (∏ w ∈ S', phaseFactor (D.phase w) (eSplit.symm (y, (0, 0)) w)) =
        ∏ w : V', phaseFactor (D.phase w.1) (y w) := by
      rw [← Finset.prod_coe_sort S', ← Fintype.prod_equiv eS'
        (fun w => phaseFactor (D.phase w.1) (y w))
        (fun w => phaseFactor (D.phase w.1) (eSplit.symm (y, (0, 0)) w.1))]
      intro w; simp [eS', eSplit, w.2.1, w.2.2]
    rw [hS'_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    simp only [pivot, phaseFactor_add, bitSign_add]
    have h1 : phaseFactor (if D.graph.Adj u w.1 ∧ D.graph.Adj v w.1 then Real.pi else 0) (y w) =
        bitSign (if D.graph.Adj u w.1 ∧ D.graph.Adj v w.1 then y w else 0) := by
      split_ifs <;> simp [phaseFactor_pi, phaseFactor_zero_phase]
    have h2 : phaseFactor (if D.graph.Adj u w.1 then (b.val : ℝ) * Real.pi else 0) (y w) =
        bitSign (if D.graph.Adj u w.1 then b * y w else 0) := by
      split_ifs
      · rw [phaseFactor_natMul_pi, ZMod.natCast_zmod_val]
      · simp [phaseFactor_zero_phase]
    have h3 : phaseFactor (if D.graph.Adj v w.1 then (a.val : ℝ) * Real.pi else 0) (y w) =
        bitSign (if D.graph.Adj v w.1 then a * y w else 0) := by
      split_ifs
      · rw [phaseFactor_natMul_pi, ZMod.natCast_zmod_val]
      · simp [phaseFactor_zero_phase]
    rw [h1, h2, h3]; ring
  have hedge_prod :
      edgePhase (D.pivot u v a b).graph Finset.univ y =
        edgePhase D.graph S' (eSplit.symm (y, (0, 0))) *
          ∏ e ∈ (Finset.univ : Finset (Sym2 V')).filter (fun e => ¬ e.IsDiag),
            bitSign (Sym2.lift ⟨fun p q => fu p * fv q + fu q * fv p,
              fun p q => by dsimp only; ring⟩ e) := by
    let g_orig : Sym2 V' → ℂ := fun e =>
      if e ∈ (D.graph.induce {w : V | w ≠ u ∧ w ≠ v}).edgeFinset
      then Sym2.lift ⟨fun p q => bitSign (y p * y q), fun p q => by dsimp only; rw [mul_comm]⟩ e
      else 1
    let g_toggle : Sym2 V' → ℂ := fun e =>
      if ¬ e.IsDiag
      then bitSign (Sym2.lift ⟨fun p q => fu p * fv q + fu q * fv p,
        fun p q => by dsimp only; ring⟩ e)
      else 1
    let g_new : Sym2 V' → ℂ := fun e =>
      if e ∈ (pivotGraph D.graph u v).edgeFinset
      then Sym2.lift ⟨fun p q => bitSign (y p * y q), fun p q => by dsimp only; rw [mul_comm]⟩ e
      else 1
    have hpoint : ∀ e : Sym2 V', g_new e = g_orig e * g_toggle e := fun e => by
      induction e using Sym2.ind with
      | _ p q =>
        simp only [g_new, g_orig, g_toggle, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.induce_adj, Sym2.mk_isDiag_iff, Sym2.lift_mk]
        simp only [pivotGraph]
        by_cases hpq : p = q
        · subst hpq; simp [SimpleGraph.irrefl]
        · set P : Prop :=
              ((D.graph.Adj u p.1 ∧ D.graph.Adj v q.1) ∨
                (D.graph.Adj v p.1 ∧ D.graph.Adj u q.1)) ∧
              ¬ (D.graph.Adj u p.1 ∧ D.graph.Adj v p.1 ∧
                D.graph.Adj u q.1 ∧ D.graph.Adj v q.1)
          have hfg : fu p * fv q + fu q * fv p = if P then y p * y q else 0 := by
            rcases zmod2_eq_zero_or_one (y p) with hp | hp <;>
              rcases zmod2_eq_zero_or_one (y q) with hq | hq <;>
              by_cases h1 : D.graph.Adj u p.1 <;> by_cases h2 : D.graph.Adj v p.1 <;>
              by_cases h3 : D.graph.Adj u q.1 <;> by_cases h4 : D.graph.Adj v q.1 <;>
              simp [P, fu, fv, h1, h2, h3, h4, hp, hq, show (1 : ZMod 2) + 1 = 0 by decide]
          rw [hfg]
          have hcond :
              ((D.graph.Adj u p.1 ∧ D.graph.Adj v q.1 ∨ D.graph.Adj v p.1 ∧ D.graph.Adj u q.1) ∧
                ¬ (D.graph.Adj u p.1 ∧ D.graph.Adj v p.1 ∧
                  D.graph.Adj u q.1 ∧ D.graph.Adj v q.1)) = P := rfl
          simp_rw [hcond]
          by_cases hadj : D.graph.Adj p.1 q.1 <;> by_cases htog : P <;>
            simp [hpq, hadj, htog, bitSign_mul_self]
    have hprod_new : edgePhase (D.pivot u v a b).graph Finset.univ y = ∏ e : Sym2 V', g_new e := by
      simp only [pivot]
      rw [edgePhase_eq]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun e : Sym2 V' => e ∈ (pivotGraph D.graph u v).edgeFinset)]
      have h1 : (∏ e ∈ Finset.univ.filter
          (fun e : Sym2 V' => e ∉ (pivotGraph D.graph u v).edgeFinset), g_new e) = 1 :=
        Finset.prod_eq_one fun e he => by
          have hnot := (Finset.mem_filter.mp he).2
          simp only [g_new, hnot, ↓reduceIte]
      rw [h1, mul_one]
      have hfilt : (pivotGraph D.graph u v).edgeFinset.filter
          (fun e => ∀ w ∈ e, w ∈ (Finset.univ : Finset V')) =
          Finset.univ.filter (fun e => e ∈ (pivotGraph D.graph u v).edgeFinset) := by
        ext e; simp
      rw [hfilt]
      refine Finset.prod_congr rfl fun e he => ?_
      have hmem := (Finset.mem_filter.mp he).2
      simp only [g_new, hmem, ↓reduceIte]
      rfl
    have hprod_toggle :
        (∏ e ∈ (Finset.univ : Finset (Sym2 V')).filter (fun e => ¬ e.IsDiag),
          bitSign (Sym2.lift ⟨fun p q => fu p * fv q + fu q * fv p,
            fun p q => by dsimp only; ring⟩ e)) =
        ∏ e : Sym2 V', g_toggle e := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : Sym2 V' => ¬ e.IsDiag)]
      have h1 : (∏ e ∈ Finset.univ.filter (fun e : Sym2 V' => ¬ ¬ e.IsDiag), g_toggle e) = 1 :=
        Finset.prod_eq_one fun e he => by
          have hnot := (Finset.mem_filter.mp he).2
          dsimp only [g_toggle]; split_ifs with h
          · rfl
          · exact absurd h hnot
      rw [h1, mul_one]
      refine Finset.prod_congr rfl fun e he => ?_
      have hmem := (Finset.mem_filter.mp he).2
      dsimp only [g_toggle]; split_ifs
      rfl
    have hprod_orig :
        edgePhase D.graph S' (eSplit.symm (y, (0, 0))) = ∏ e : Sym2 V', g_orig e := by
      rw [edgePhase_eq]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun e : Sym2 V' => e ∈ (D.graph.induce {w : V | w ≠ u ∧ w ≠ v}).edgeFinset)]
      have h1 : (∏ e ∈ Finset.univ.filter
          (fun e : Sym2 V' => e ∉ (D.graph.induce {w : V | w ≠ u ∧ w ≠ v}).edgeFinset), g_orig e) =
          1 :=
        Finset.prod_eq_one fun e he => by
          have hnot := (Finset.mem_filter.mp he).2
          simp only [g_orig, hnot, ↓reduceIte]
      rw [h1, mul_one]
      symm
      refine Finset.prod_bij (fun e _ => Sym2.map Subtype.val e)
        (fun e he => ?_) (fun e₁ _ e₂ _ h => Sym2.map.injective Subtype.val_injective h)
        (fun e he => ?_) (fun e he => ?_)
      · induction e using Sym2.ind with
        | _ p q =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset,
            SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he ⊢
          exact ⟨he, fun w hw => by
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [UV, p.2.1, p.2.2]⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [UV, q.2.1, q.2.2]⟩⟩
      · induction e using Sym2.ind with
        | _ p q =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          have hp := (Finset.mem_sdiff.mp (he.2 p (Sym2.mem_mk_left _ _))).2
          have hq := (Finset.mem_sdiff.mp (he.2 q (Sym2.mem_mk_right _ _))).2
          have hp' : p ≠ u ∧ p ≠ v := by simpa [UV] using hp
          have hq' : q ≠ u ∧ q ≠ v := by simpa [UV] using hq
          refine ⟨s(⟨p, hp'⟩, ⟨q, hq'⟩), ?_, rfl⟩
          simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, he.1]
      · have hmem := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ p q =>
          dsimp only [g_orig]
          split_ifs
          simp only [Sym2.map_mk, Sym2.lift_mk, eSplit, Equiv.coe_fn_symm_mk,
            p.2.1, p.2.2, q.2.1, q.2.2, ↓reduceDIte]
          rfl
    rw [hprod_new, hprod_orig, hprod_toggle, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => hpoint e
  rw [subdiagramWeight_eq, subdiagramWeight_eq]
  rw [hphase_prod, hedge_prod]
  ring

/-- Removing an isolated vertex `u` from `D` multiplies `evalUnnorm` by `1 + e^{i α_u}`. -/
theorem evalUnnorm_deleteIsolated {V : Type*} [Fintype V] [DecidableEq V]
    (D : GraphLikeZX V) (u : V) (hiso : ∀ w, ¬ D.graph.Adj u w) :
    D.evalUnnorm =
      (1 + Complex.exp (Complex.I * (D.phase u : ℂ))) *
        (⟨D.graph.induce {v : V | v ≠ u}, fun v => D.phase v.1⟩ :
          GraphLikeZX {v : V // v ≠ u}).evalUnnorm := by
  classical
  let V' := {v : V // v ≠ u}
  let eSplit : (V → ZMod 2) ≃ (V' → ZMod 2) × ZMod 2 :=
    { toFun := fun x => (fun v => x v.1, x u)
      invFun := fun p v => if h : v = u then p.2 else p.1 ⟨v, h⟩
      left_inv := fun x => by ext v; by_cases h : v = u <;> simp [h]
      right_inv := fun ⟨y, b⟩ => by
        ext v
        · simp [v.2]
        · simp }
  rw [evalUnnorm_eq_sum, evalUnnorm_eq_sum]
  rw [← Fintype.sum_equiv eSplit.symm _ (fun x => D.subdiagramWeight Finset.univ x) (fun _ => rfl),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  let S' : Finset V := Finset.univ.erase u
  have hdisj : Disjoint ({u} : Finset V) S' :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u _)
  have hunion : ({u} : Finset V) ∪ S' = Finset.univ := Finset.insert_erase (Finset.mem_univ u)
  have hS'_eq : ∀ b : ZMod 2,
      D.subdiagramWeight Finset.univ (eSplit.symm (y, b)) =
        phaseFactor (D.phase u) b *
          (⟨D.graph.induce {v : V | v ≠ u}, fun v => D.phase v.1⟩ : GraphLikeZX V').subdiagramWeight
            Finset.univ y := fun b => by
    rw [← hunion, D.subdiagramWeight_union_disjoint hdisj]
    have hcross : (∑ a : {v // v ∈ ({u} : Finset V)}, ∑ w : {v // v ∈ S'},
        eSplit.symm (y, b) a.1 * biadjMatrix D.graph {u} S' a w * eSplit.symm (y, b) w.1) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun w _ => ?_
      have ha : a.1 = u := Finset.mem_singleton.mp a.2
      simp [biadjMatrix_apply, ha, hiso]
    rw [hcross, bitSign_zero, mul_one]
    have hu_eq : D.subdiagramWeight {u} (eSplit.symm (y, b)) = phaseFactor (D.phase u) b := by
      rw [subdiagramWeight_eq, edgePhase_eq]
      have hemp : D.graph.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ ({u} : Finset V)) = ∅ := by
        ext e
        induction e using Sym2.ind with
        | _ a c =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            Sym2.mem_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          intro hadj hall
          exact hadj.ne ((hall a (Or.inl rfl)).trans (hall c (Or.inr rfl)).symm)
      rw [hemp, Finset.prod_empty, Finset.prod_singleton, mul_one]
      simp [eSplit]
    rw [hu_eq]
    congr 1
    rw [subdiagramWeight_eq, subdiagramWeight_eq, edgePhase_eq, edgePhase_eq]
    congr 1
    · let eS' : V' ≃ {v // v ∈ S'} :=
        { toFun := fun v => ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩
          invFun := fun w => ⟨w.1, (Finset.mem_erase.mp w.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Finset.prod_coe_sort S', ← Fintype.prod_equiv eS'
        (fun v => phaseFactor (D.phase v.1) (y v))
        (fun w => phaseFactor (D.phase w.1) (eSplit.symm (y, b) w.1))]
      intro v; simp [eS', eSplit, v.2]
    · symm
      refine Finset.prod_bij (fun e _ => Sym2.map Subtype.val e)
        (fun e he => ?_) (fun e₁ _ e₂ _ h => Sym2.map.injective Subtype.val_injective h)
        (fun e he => ?_) (fun e _ => ?_)
      · induction e using Sym2.ind with
        | _ a c =>
          simp only [Finset.mem_filter, Finset.mem_univ, implies_true, and_true,
            SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he ⊢
          exact ⟨he, fun v hv => by
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩
            · exact Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ _⟩⟩
      · induction e using Sym2.ind with
        | _ a c =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          have ha : a ≠ u := (Finset.mem_erase.mp (he.2 a (Sym2.mem_mk_left _ _))).1
          have hc : c ≠ u := (Finset.mem_erase.mp (he.2 c (Sym2.mem_mk_right _ _))).1
          refine ⟨s(⟨a, ha⟩, ⟨c, hc⟩), ?_, rfl⟩
          simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, he.1]
      · induction e using Sym2.ind with
        | _ a c =>
          simp only [Sym2.map_mk, Sym2.lift_mk, eSplit, Equiv.coe_fn_symm_mk,
            a.2, c.2, ↓reduceDIte]
          rfl
  simp_rw [hS'_eq]
  have hsum2 : ∀ f : ZMod 2 → ℂ, (∑ b : ZMod 2, f b) = f 0 + f 1 := sum_zmod2
  rw [hsum2]
  simp only [phaseFactor_zero, phaseFactor_one]
  ring

/-- **Phase unfusing** at a vertex `v` of `D`: replaces `v`'s phase `α_v` by `0` and attaches a
2-vertex gadget chain `v — root(0) — leaf(α_v)` (living on `V ⊕ Bool`, where `Sum.inr false` is
the new `0`-phase gadget root and `Sum.inr true` is the new degree-1 leaf carrying `α_v`). -/
noncomputable def unfusePhase {V : Type*} (D : GraphLikeZX V) (v : V) :
    GraphLikeZX (V ⊕ Bool) where
  graph :=
    { Adj := fun x y => match x, y with
        | .inl a, .inl b => D.graph.Adj a b
        | .inl a, .inr false => a = v
        | .inr false, .inl a => a = v
        | .inr false, .inr true => True
        | .inr true, .inr false => True
        | _, _ => False
      symm := ⟨fun x y => by
        rcases x with a | (_ | _) <;> rcases y with b | (_ | _) <;>
          simp [D.graph.adj_comm]⟩
      loopless := ⟨fun x => by
        rcases x with a | (_ | _)
        · exact D.graph.loopless.irrefl a
        · exact id
        · exact id⟩ }
  phase x :=
    let _ := Classical.decEq V
    match x with
    | .inl a => if a = v then 0 else D.phase a
    | .inr false => 0
    | .inr true => D.phase v

/-- **Exact phase-unfusing identity**: `(D.unfusePhase v).evalUnnorm = 2 * D.evalUnnorm`. -/
theorem evalUnnorm_unfusePhase {V : Type*} [Fintype V]
    (D : GraphLikeZX V) (v : V) :
    (D.unfusePhase v).evalUnnorm = 2 * D.evalUnnorm := by
  classical
  let D' := D.unfusePhase v
  let eSplit : (V ⊕ Bool → ZMod 2) ≃ (V → ZMod 2) × (ZMod 2 × ZMod 2) :=
    { toFun := fun x => (fun a => x (.inl a), (x (.inr false), x (.inr true)))
      invFun := fun p z => match z with
        | .inl a => p.1 a
        | .inr false => p.2.1
        | .inr true => p.2.2
      left_inv := fun x => by ext z; rcases z with a | (_ | _) <;> rfl
      right_inv := fun ⟨y, r, l⟩ => rfl }
  rw [evalUnnorm_eq_sum, evalUnnorm_eq_sum]
  rw [← Fintype.sum_equiv eSplit.symm _ (fun x => D'.subdiagramWeight Finset.univ x) (fun _ => rfl),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  let S_L : Finset (V ⊕ Bool) := Finset.univ.image Sum.inl
  let S_R : Finset (V ⊕ Bool) := {Sum.inr false, Sum.inr true}
  have hdisj : Disjoint S_L S_R := by
    rw [Finset.disjoint_left]
    intro z hzL hzR
    rcases Finset.mem_image.mp hzL with ⟨a, _, rfl⟩
    simp [S_R] at hzR
  have hunion : S_L ∪ S_R = Finset.univ := by
    ext z
    rcases z with a | (_ | _)
    · simp [S_L]
    · simp [S_R]
    · simp [S_R]
  have hterm : ∀ p : ZMod 2 × ZMod 2,
      D'.subdiagramWeight Finset.univ (eSplit.symm (y, p)) =
        D'.subdiagramWeight S_L (eSplit.symm (y, (0, 0))) *
          phaseFactor (D.phase v) p.2 *
          bitSign (p.1 * (y v + p.2)) := fun ⟨xr, xl⟩ => by
    rw [← hunion, D'.subdiagramWeight_union_disjoint hdisj]
    have hSL_eq : D'.subdiagramWeight S_L (eSplit.symm (y, (xr, xl))) =
        D'.subdiagramWeight S_L (eSplit.symm (y, (0, 0))) :=
      D'.subdiagramWeight_congr S_L fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩; rfl
    have hSR_eq : D'.subdiagramWeight S_R (eSplit.symm (y, (xr, xl))) =
        phaseFactor (D.phase v) xl * bitSign (xr * xl) := by
      rw [subdiagramWeight_eq, edgePhase_eq]
      rw [Finset.prod_pair (fun h => Bool.noConfusion (Sum.inr.inj h))]
      have hphaseR :
          phaseFactor (D'.phase (Sum.inr false)) (eSplit.symm (y, (xr, xl)) (.inr false)) = 1 := by
        simp [D', unfusePhase, phaseFactor_zero_phase]
      have hphaseL :
          phaseFactor (D'.phase (Sum.inr true)) (eSplit.symm (y, (xr, xl)) (.inr true)) =
          phaseFactor (D.phase v) xl := by
        simp [D', unfusePhase, eSplit]
      have hedgeR : D'.graph.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S_R) =
          {s(Sum.inr false, Sum.inr true)} := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            Finset.mem_singleton, Sym2.eq_iff, S_R, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hab, hall⟩
            have ha := hall a (Sym2.mem_mk_left _ _)
            have hb := hall b (Sym2.mem_mk_right _ _)
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hab.ne
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hab.ne
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨trivial, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp⟩
            · exact ⟨trivial, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp⟩
      rw [hphaseR, hphaseL, one_mul, hedgeR, Finset.prod_singleton, Sym2.lift_mk]
      rfl
    have hcross :
        (∑ a : {z // z ∈ S_L}, ∑ w : {z // z ∈ S_R},
          eSplit.symm (y, (xr, xl)) a.1 * biadjMatrix D'.graph S_L S_R a w *
            eSplit.symm (y, (xr, xl)) w.1) =
        xr * y v := by
      let eL : V ≃ {z // z ∈ S_L} :=
        { toFun := fun a => ⟨.inl a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
          invFun := fun z => match z with
            | ⟨.inl a, _⟩ => a
            | ⟨.inr _, h⟩ => absurd h (by simp [S_L])
          left_inv := fun _ => rfl
          right_inv := fun ⟨z, hz⟩ => by
            rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩; rfl }
      let eR : Bool ≃ {z // z ∈ S_R} :=
        { toFun := fun b => ⟨.inr b, by cases b <;> simp [S_R]⟩
          invFun := fun z => match z with
            | ⟨.inr b, _⟩ => b
            | ⟨.inl _, h⟩ => absurd h (by simp [S_R])
          left_inv := fun _ => rfl
          right_inv := fun ⟨z, hz⟩ => by
            simp only [S_R, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> rfl }
      rw [← Fintype.sum_equiv eL _ _ (fun _ => rfl)]
      rw [Finset.sum_eq_single v]
      · rw [← Fintype.sum_equiv eR _ _ (fun _ => rfl), Fintype.sum_bool]
        simp [eL, eR, biadjMatrix_apply, D', unfusePhase, eSplit, mul_comm]
      · intro a _ hav
        rw [← Fintype.sum_equiv eR _ _ (fun _ => rfl), Fintype.sum_bool]
        simp [eL, eR, biadjMatrix_apply, D', unfusePhase, hav]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [hSL_eq, hSR_eq, hcross, mul_add, bitSign_add]
    ring
  simp_rw [hterm, mul_assoc]
  rw [← Finset.mul_sum]
  have hinner :
      (∑ p : ZMod 2 × ZMod 2, phaseFactor (D.phase v) p.2 * bitSign (p.1 * (y v + p.2))) =
      2 * phaseFactor (D.phase v) (y v) := by
    rw [Fintype.sum_prod_type_right]
    have hsum1 : ∀ xl : ZMod 2,
        (∑ xr : ZMod 2, phaseFactor (D.phase v) xl * bitSign (xr * (y v + xl))) =
        if xl = y v then 2 * phaseFactor (D.phase v) xl else 0 := fun xl => by
      rw [← Finset.mul_sum, sum_bitSign_mul]
      have hiff : (y v + xl = 0) ↔ xl = y v := by
        rcases zmod2_eq_zero_or_one (y v) with hy | hy <;>
          rcases zmod2_eq_zero_or_one xl with hx | hx <;>
          simp [hy, hx, show (1 : ZMod 2) + 1 = 0 by decide]
      by_cases h : xl = y v
      · have h0 : y v + xl = 0 := hiff.mpr h
        rw [h0]
        simp only [↓reduceIte, h]
        ring
      · have hne : y v + xl ≠ 0 := fun h0 => h (hiff.mp h0)
        simp only [hne, ↓reduceIte, h, mul_zero]
    simp_rw [hsum1]
    rw [Finset.sum_ite_eq' Finset.univ (y v)]
    simp
  rw [hinner]
  have hbase :
      D'.subdiagramWeight S_L (eSplit.symm (y, (0, 0))) * phaseFactor (D.phase v) (y v) =
        D.subdiagramWeight Finset.univ y := by
    rw [subdiagramWeight_eq, subdiagramWeight_eq, edgePhase_eq, edgePhase_eq]
    have hph :
        (∏ z ∈ S_L, phaseFactor (D'.phase z) (eSplit.symm (y, (0, 0)) z)) *
          phaseFactor (D.phase v) (y v) =
        ∏ a : V, phaseFactor (D.phase a) (y a) := by
      rw [Finset.prod_image (fun a _ b _ h => Sum.inl.inj h)]
      change (∏ a : V, phaseFactor (D'.phase (.inl a)) (y a)) *
          phaseFactor (D.phase v) (y v) = _
      rw [← Finset.mul_prod_erase Finset.univ (fun a => phaseFactor (D'.phase (.inl a)) (y a))
        (Finset.mem_univ v),
        ← Finset.mul_prod_erase Finset.univ (fun a => phaseFactor (D.phase a) (y a))
        (Finset.mem_univ v)]
      have hv0 : phaseFactor (D'.phase (.inl v)) (y v) = 1 := by
        simp [D', unfusePhase, phaseFactor_zero_phase]
      rw [hv0, one_mul, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun a ha => ?_
      have hav : a ≠ v := (Finset.mem_erase.mp ha).1
      simp [D', unfusePhase, hav]
    have hed :
        (∏ e ∈ D'.graph.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S_L),
          Sym2.lift ⟨fun a b => bitSign (eSplit.symm (y, (0, 0)) a * eSplit.symm (y, (0, 0)) b),
            fun a b => by dsimp only; rw [mul_comm]⟩ e) =
        ∏ e ∈ D.graph.edgeFinset.filter (fun e => ∀ a ∈ e, a ∈ (Finset.univ : Finset V)),
          Sym2.lift ⟨fun a b => bitSign (y a * y b),
            fun a b => by dsimp only; rw [mul_comm]⟩ e := by
      symm
      refine Finset.prod_bij (fun e _ => Sym2.map Sum.inl e)
        (fun e he => ?_) (fun e₁ _ e₂ _ h => Sym2.map.injective Sum.inl_injective h)
        (fun e he => ?_) (fun e _ => ?_)
      · induction e using Sym2.ind with
        | _ a b =>
          simp only [Finset.mem_filter, Finset.mem_univ, implies_true, and_true,
            SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
          exact ⟨he, fun z hz => by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
              exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · induction e using Sym2.ind with
        | _ a b =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          rcases Finset.mem_image.mp (he.2 a (Sym2.mem_mk_left _ _)) with ⟨a', _, rfl⟩
          rcases Finset.mem_image.mp (he.2 b (Sym2.mem_mk_right _ _)) with ⟨b', _, rfl⟩
          refine ⟨s(a', b'), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, implies_true, and_true,
            SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact he.1
      · induction e using Sym2.ind with
        | _ a b => simp [eSplit]
    rw [← hph, ← hed]
    ring
  rw [← hbase]
  ring

/-! ### Semantic Phase and Adjacency Preservation Lemmas -/

/-- Local complementation preserves `IsCliffordPhase` pointwise at every surviving vertex. -/
theorem isCliffordPhase_localComplement_iff {V : Type*} (D : GraphLikeZX V) (u : V) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (v : {w : V // w ≠ u}) :
    IsCliffordPhase ((D.localComplement u s).phase v) ↔ IsCliffordPhase (D.phase v.1) := by
  classical
  change IsCliffordPhase (if D.graph.Adj u v.1 then D.phase v.1 - s * (Real.pi / 2)
    else D.phase v.1) ↔ IsCliffordPhase (D.phase v.1)
  by_cases hadj : D.graph.Adj u v.1
  · simp only [hadj, ↓reduceIte, sub_eq_add_neg]
    have hshift : IsCliffordPhase (-(s * (Real.pi / 2))) := by
      rcases hs with rfl | rfl
      · exact (isCliffordPhase_iff _).mpr ⟨-1, by push_cast; ring⟩
      · exact (isCliffordPhase_iff _).mpr ⟨1, by push_cast; ring⟩
    exact isCliffordPhase_add_iff_right hshift
  · simp only [hadj, ↓reduceIte]

/-- Adjacency characterization of `D.pivot u v a b`. -/
theorem pivot_adj_iff {V : Type*} (D : GraphLikeZX V) (u v : V) (a b : ZMod 2)
    (p q : {w : V // w ≠ u ∧ w ≠ v}) :
    (D.pivot u v a b).graph.Adj p q ↔
      p ≠ q ∧
        (D.graph.Adj p.1 q.1 ↔
          ¬ (((D.graph.Adj u p.1 ∧ D.graph.Adj v q.1) ∨
              (D.graph.Adj v p.1 ∧ D.graph.Adj u q.1)) ∧
            ¬ (D.graph.Adj u p.1 ∧ D.graph.Adj v p.1 ∧
              D.graph.Adj u q.1 ∧ D.graph.Adj v q.1))) := by
  exact Iff.rfl

/-- Pivoting shifts surviving phases only by integer multiples of `π`, preserving `IsPauliPhase`. -/
theorem isPauliPhase_pivot_iff {V : Type*} (D : GraphLikeZX V) (u v : V) (a b : ZMod 2)
    (w : {x : V // x ≠ u ∧ x ≠ v}) :
    IsPauliPhase ((D.pivot u v a b).phase w) ↔ IsPauliPhase (D.phase w.1) := by
  classical
  change IsPauliPhase (D.phase w.1 +
    (if D.graph.Adj u w.1 ∧ D.graph.Adj v w.1 then Real.pi else 0) +
    (if D.graph.Adj u w.1 then (b.val : ℝ) * Real.pi else 0) +
    (if D.graph.Adj v w.1 then (a.val : ℝ) * Real.pi else 0)) ↔ IsPauliPhase (D.phase w.1)
  have h1 : IsPauliPhase (if D.graph.Adj u w.1 ∧ D.graph.Adj v w.1 then Real.pi else 0) := by
    split_ifs
    · exact isPauliPhase_pi
    · exact isPauliPhase_zero
  have h2 : IsPauliPhase (if D.graph.Adj u w.1 then (b.val : ℝ) * Real.pi else 0) := by
    split_ifs
    · exact (isPauliPhase_iff _).mpr ⟨(b.val : ℤ), by simp⟩
    · exact isPauliPhase_zero
  have h3 : IsPauliPhase (if D.graph.Adj v w.1 then (a.val : ℝ) * Real.pi else 0) := by
    split_ifs
    · exact (isPauliPhase_iff _).mpr ⟨(a.val : ℤ), by simp⟩
    · exact isPauliPhase_zero
  rw [isPauliPhase_add_iff_right h3, isPauliPhase_add_iff_right h2, isPauliPhase_add_iff_right h1]

/-- Pivoting shifts surviving phases only by integer multiples of `π`, preserving
`IsCliffordPhase`. -/
theorem isCliffordPhase_pivot_iff {V : Type*} (D : GraphLikeZX V) (u v : V) (a b : ZMod 2)
    (w : {x : V // x ≠ u ∧ x ≠ v}) :
    IsCliffordPhase ((D.pivot u v a b).phase w) ↔ IsCliffordPhase (D.phase w.1) := by
  classical
  change IsCliffordPhase (D.phase w.1 +
    (if D.graph.Adj u w.1 ∧ D.graph.Adj v w.1 then Real.pi else 0) +
    (if D.graph.Adj u w.1 then (b.val : ℝ) * Real.pi else 0) +
    (if D.graph.Adj v w.1 then (a.val : ℝ) * Real.pi else 0)) ↔ IsCliffordPhase (D.phase w.1)
  have hpi : ∀ k : ℕ, IsCliffordPhase ((k : ℝ) * Real.pi) := fun k =>
    (isCliffordPhase_iff _).mpr ⟨2 * (k : ℤ), by push_cast; ring⟩
  have h1 : IsCliffordPhase (if D.graph.Adj u w.1 ∧ D.graph.Adj v w.1 then Real.pi else 0) := by
    split_ifs
    · simpa using hpi 1
    · exact isCliffordPhase_zero
  have h2 : IsCliffordPhase (if D.graph.Adj u w.1 then (b.val : ℝ) * Real.pi else 0) := by
    split_ifs
    · exact hpi b.val
    · exact isCliffordPhase_zero
  have h3 : IsCliffordPhase (if D.graph.Adj v w.1 then (a.val : ℝ) * Real.pi else 0) := by
    split_ifs
    · exact hpi a.val
    · exact isCliffordPhase_zero
  rw [isCliffordPhase_add_iff_right h3, isCliffordPhase_add_iff_right h2,
    isCliffordPhase_add_iff_right h1]

/-- Adjacency between original vertices in `D.unfusePhase v`. -/
theorem unfusePhase_adj_inl_inl {V : Type*} (D : GraphLikeZX V) (v a b : V) :
    (D.unfusePhase v).graph.Adj (.inl a) (.inl b) ↔ D.graph.Adj a b := by
  exact Iff.rfl

/-- Adjacency between an original vertex and the unfused root `.inr false`. -/
theorem unfusePhase_adj_inl_false {V : Type*} (D : GraphLikeZX V) (v a : V) :
    (D.unfusePhase v).graph.Adj (.inl a) (.inr false) ↔ a = v := by
  exact Iff.rfl

/-- No original vertex is adjacent to the unfused leaf `.inr true`. -/
theorem unfusePhase_not_adj_inl_true {V : Type*} (D : GraphLikeZX V) (v a : V) :
    ¬ (D.unfusePhase v).graph.Adj (.inl a) (.inr true) := by
  exact id

/-- The unfused root `.inr false` and leaf `.inr true` are adjacent. -/
theorem unfusePhase_adj_false_true {V : Type*} (D : GraphLikeZX V) (v : V) :
    (D.unfusePhase v).graph.Adj (.inr false) (.inr true) := by
  exact trivial

/-- The phase of `.inl v` after `D.unfusePhase v` is `0`. -/
theorem unfusePhase_phase_inl_eq {V : Type*} (D : GraphLikeZX V) (v : V) :
    (D.unfusePhase v).phase (.inl v) = 0 := by
  unfold unfusePhase; simp

/-- The phase of `.inl a` (`a ≠ v`) after `D.unfusePhase v` is unchanged. -/
theorem unfusePhase_phase_inl_ne {V : Type*} (D : GraphLikeZX V) {v a : V} (h : a ≠ v) :
    (D.unfusePhase v).phase (.inl a) = D.phase a := by
  unfold unfusePhase; simp [h]

/-- The phase of the unfused root `.inr false` is `0`. -/
theorem unfusePhase_phase_inr_false {V : Type*} (D : GraphLikeZX V) (v : V) :
    (D.unfusePhase v).phase (.inr false) = 0 := by
  exact rfl

/-- The phase of the unfused leaf `.inr true` is `D.phase v`. -/
theorem unfusePhase_phase_inr_true {V : Type*} (D : GraphLikeZX V) (v : V) :
    (D.unfusePhase v).phase (.inr true) = D.phase v := by
  exact rfl

end GraphLikeZX

end Papers.arxiv_2603_06764
