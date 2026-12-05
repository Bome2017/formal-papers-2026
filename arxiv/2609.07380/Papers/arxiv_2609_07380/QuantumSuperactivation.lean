module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bora Ulu, Mirjam Weilenmann, Nicolas
   Brunner, "Multi-copy and Catalytic Superactivation of Genuine Multipartite Nonlocality",
   arXiv:2609.07380 (v1), https://arxiv.org/abs/2609.07380v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07380.CatalyticAppendixE
public import Papers.arxiv_2609_07380.HardyFamily

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Multi-Copy and Catalytic Superactivation of Genuine Multipartite Nonlocality

Formalization of `Section 4` (`\label{and_wiring}`, `Proposition 1` `\label{prop1}`),
`Appendix C` (`Lemmas B.1–B.2` `\label{lem_B1}`, and proof of Proposition 1),
and concrete Hardy-family catalytic superactivation instantiations of `Appendix D` (Eq. `(825)`)
and `Appendix E` (lines 828–903) in Bora Ulu, Mirjam Weilenmann, and Nicolas Brunner,
*Multi-copy and Catalytic Superactivation of Genuine Multipartite Nonlocality*
(`arXiv:2609.07380v1`).

## Main declarations

- `Papers.arxiv_2609_07380.liftedWitness_eq_zero_of_support_one`,
  `Papers.arxiv_2609_07380.liftedWitness_eq_zero_of_marginal_one`,
  `Papers.arxiv_2609_07380.liftedWitness_eq_zero_zero_of_proportional`,
  `Papers.arxiv_2609_07380.hardyProdBox`,
  `Papers.arxiv_2609_07380.liftedBipartite_hardyProdBox`,
  `Papers.arxiv_2609_07380.liftedWitness_hardyProdBox`,
  `Papers.arxiv_2609_07380.liftedWitness_hardyProdBox_pos`.
- `Papers.arxiv_2609_07380.hardyWiredBox`,
  `Papers.arxiv_2609_07380.isQuantumBehaviour_hardyWiredBox`,
  `Papers.arxiv_2609_07380.isNonSignalling_hardyWiredBox`,
  `Papers.arxiv_2609_07380.liftedWitness_hardyWiredBox`,
  `Papers.arxiv_2609_07380.liftedWitness_hardyWiredBox_three`,
  `Papers.arxiv_2609_07380.liftedWitness_hardyWiredBox_pos`,
  `Papers.arxiv_2609_07380.isGMNL_hardyWiredBox`,
  `Papers.arxiv_2609_07380.proposition1_quantum_superactivation`.
- `Papers.arxiv_2609_07380.catalytic_hardyFamilyBox_general`,
  `Papers.arxiv_2609_07380.catalytic_hardyFamilyBox_appendixE`.

## Source correspondence

- `paper__.tex`, Section 4 (lines 329–371), Appendix C (lines
  603–712), Appendix D (lines 822–826), and Appendix E (lines 828–903).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07380

private lemma univ_sum_eq_single {α : Type*} [Fintype α] (a : α) (g : α → ℝ)
    (hz : ∀ x, x ≠ a → g x = 0) : (∑ x : α, g x) = g a :=
  Finset.sum_eq_single a (fun x _ hx ↦ hz x hx) (fun h ↦ absurd (Finset.mem_univ _) h)

private lemma univ_sum_ite_eq {α : Type*} [Fintype α] (a : α) (f : α → ℝ)
    {P : α → Prop} [DecidablePred P] (ha : P a) (hz : ∀ x, P x → x = a) :
    (∑ x : α, if P x then f x else 0) = f a := by
  rw [univ_sum_eq_single a _ fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hz x h) hx,
    ite_eq_left_iff.mpr fun h ↦ absurd ha h]

private lemma lifted_prod_zero {K m : ℕ} (hK : 0 < K)
    (f : Fin m → LiftedAlphabet K ⟨0, hK⟩) (k : Fin (K - 1)) :
    (∏ ℓ, f ℓ) k = ∏ ℓ, f ℓ k := by
  let g : Fin m → Fin (K - 1) → Fin 2 := f
  change (∏ ℓ, g ℓ) k = ∏ ℓ, g ℓ k
  exact Finset.prod_apply k Finset.univ g

/-! ### 1. Appendix C Lemmas -/

section AppendixCLemmas

/-- **Lemma B.1 (`\label{lem_B1}`, support form)**: if party `0`'s `j`-th bit and party `j + 1`
only have nonzero probability when both equal `1`, then `I_K(P) = 0`. -/
theorem liftedWitness_eq_zero_of_support_one {K : ℕ} (hK : 2 ≤ K)
    {P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K)} (j : Fin (K - 1))
    (hSupp : ∀ a x, a ⟨0, by omega⟩ j ≠ 1 ∨ a ⟨j.1 + 1, by omega⟩ ≠ 1 → P a x = 0) :
    liftedWitness K (by omega) P = 0 := by
  have h00 : P (liftedZero K) (liftedZero K) = 0 := hSupp _ _ (Or.inr (by
    rw [liftedZero_succ, ← liftedOne_eq_one, liftedOne_succ]
    change (0 : Fin 2) ≠ 1; decide))
  have hk_ne : ∀ k : Fin (K - 1), k ≠ j →
      liftedBipartite K (by omega) P k = fun _ _ ↦ 0 := fun k hkj ↦ by
    ext out inp; rw [liftedBipartite_apply]
    refine Finset.sum_eq_zero fun a₁ _ ↦ ?_
    split_ifs
    · exact hSupp _ _ (Or.inr (by
        have hne : j.1 ≠ k.1 := fun h ↦ hkj (Fin.ext h.symm)
        rw [liftedOutputTuple_succ, ← liftedOne_eq_one, liftedOne_succ]
        simp only [hne, ↓reduceIte]; change (0 : Fin 2) ≠ 1; decide))
    · rfl
  have hkj : ∀ u v p q : Fin 2, (u = 0 ∨ v = 0) →
      liftedBipartite K (by omega) P j ![u, v] ![p, q] = 0 := fun u v p q huv ↦ by
    rw [liftedBipartite_eval]; refine Finset.sum_eq_zero fun a₁ _ ↦ ?_
    split_ifs with ha
    · rcases huv with rfl | rfl
      · exact hSupp _ _ (Or.inl (by simp [ha]))
      · exact hSupp _ _ (Or.inr (by
          rw [liftedOutputTuple_succ, ← liftedOne_eq_one, liftedOne_succ]
          simp only [ite_self]; change (0 : Fin 2) ≠ 1; decide))
    · rfl
  have hj_ch : hardyFunctional (liftedBipartite K (by omega) P j) = 0 := by
    rw [hardyFunctional_def, hkj 0 0 0 0 (Or.inl rfl), hkj 0 1 0 1 (Or.inl rfl),
      hkj 1 0 1 0 (Or.inr rfl), hkj 0 0 1 1 (Or.inl rfl)]; norm_num
  rw [liftedWitness_def, Finset.sum_eq_zero (fun k _ ↦ by
      by_cases hk : k = j
      · subst hk; exact hj_ch
      · rw [hk_ne k hk]; simp [hardyFunctional_def]),
    h00, Finset.sum_eq_zero (fun k _ ↦ by
      by_cases hk : k = j
      · subst hk; exact hkj 0 0 0 0 (Or.inl rfl)
      · rw [hk_ne k hk])]
  norm_num

/-- **Lemma B.1 (`\label{lem_B1}`, lines 608–620)**: if `P` is a valid behaviour and there exists
`j : Fin (K - 1)` such that `P(a_{j+1} = 1 | x) = 1` and `P(a_1^j = 1 | x) = 1` for all `x`, then
`I_K(P) = 0`. -/
theorem liftedWitness_eq_zero_of_marginal_one {K : ℕ} (hK : 2 ≤ K)
    {P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K)} (hP : IsBehaviour P) (j : Fin (K - 1))
    (hj1 : ∀ x, (∑ a : ∀ i, LiftedAlphabet K i, if a ⟨j.1 + 1, by omega⟩ = 1 then P a x else 0) = 1)
    (hj0 : ∀ x, (∑ a : ∀ i, LiftedAlphabet K i, if a ⟨0, by omega⟩ j = 1 then P a x else 0) = 1) :
    liftedWitness K (by omega) P = 0 := by
  refine liftedWitness_eq_zero_of_support_one hK j fun a x hne ↦ ?_
  have hcomp : ∀ (Q : (∀ i, LiftedAlphabet K i) → Prop) [DecidablePred Q],
      (∑ b : ∀ i, LiftedAlphabet K i, if Q b then P b x else 0) = 1 → ¬ Q a → P a x = 0 := by
    intro Q _ hQ hna
    have hsplit : (∑ b : ∀ i, LiftedAlphabet K i, if Q b then P b x else 0) +
        (∑ b : ∀ i, LiftedAlphabet K i, if ¬ Q b then P b x else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      trans ∑ b : ∀ i, LiftedAlphabet K i, P b x
      · exact Finset.sum_congr rfl fun b _ ↦ by by_cases hQb : Q b <;> simp [hQb]
      · exact hP.sum_eq_one x
    have hzero : (∑ b : ∀ i, LiftedAlphabet K i, if ¬ Q b then P b x else 0) = 0 := by linarith
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
      by_cases hQb : Q b <;> simp [hQb, hP.nonneg b x]).mp hzero a (Finset.mem_univ a)
    simpa [hna] using hmem
  rcases hne with hne0 | hne1 <;> [exact hcomp _ (hj0 x) hne0; exact hcomp _ (hj1 x) hne1]

private lemma liftedWitness_detBehaviour_one {K : ℕ} (hK : 2 ≤ K) :
    liftedWitness K (by omega) (detBehaviour (fun _ _ ↦ (1 : LiftedAlphabet K _))) = 0 := by
  refine liftedWitness_eq_zero_of_support_one hK ⟨0, by omega⟩ fun a x hne ↦ ?_
  rw [detBehaviour_def, ite_eq_right_iff]; intro h
  rcases hne with h0 | h1
  · exact absurd (congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩) h0
  · exact absurd (congrFun h ⟨1, by omega⟩) h1

/-- **Lemma B.2 (`\label{lem_B2}`, general proportionality identity)**: if `Q^P_k = c_k · Q_H`
for a correlation `Q_H` with `Q_H(01|01) = Q_H(10|10) = Q_H(00|11) = 0`, then
`I_K(P) = P(0 | 0)`. -/
theorem liftedWitness_eq_zero_zero_of_proportional {K : ℕ} (hK : 2 ≤ K)
    (P : Behaviour (LiftedAlphabet K) (LiftedAlphabet K))
    (Q_H : Behaviour (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2))
    (c : Fin (K - 1) → ℝ)
    (hprop : ∀ k u v p q, liftedBipartite K (by omega) P k ![u, v] ![p, q] =
      c k * Q_H ![u, v] ![p, q])
    (h01 : Q_H ![0, 1] ![0, 1] = 0) (h10 : Q_H ![1, 0] ![1, 0] = 0)
    (h11 : Q_H ![0, 0] ![1, 1] = 0) :
    liftedWitness K (by omega) P = P (liftedZero K) (liftedZero K) := by
  have hch : ∀ k : Fin (K - 1), hardyFunctional (liftedBipartite K (by omega) P k) =
      liftedBipartite K (by omega) P k ![0, 0] ![0, 0] := fun k ↦ by
    rw [hardyFunctional_def, hprop, hprop, hprop, hprop, h01, h10, h11]; ring
  rw [liftedWitness_def]; simp_rw [hch]; ring

/-- Product of `K - 1` independent Hardy correlations `∏_{k=2}^K P_H(a_1^k, a_k | x_1^k, x_k)`
(`Appendix C`, Eq. `\label{this_dist}`). -/
def hardyProdBox (K : ℕ) (hK : 2 ≤ K) (t : ℝ) :
    Behaviour (LiftedAlphabet K) (LiftedAlphabet K) :=
  fun a x ↦ ∏ k : Fin (K - 1),
    hardyBox t ![a ⟨0, by omega⟩ k, a ⟨k.1 + 1, by omega⟩]
               ![x ⟨0, by omega⟩ k, x ⟨k.1 + 1, by omega⟩]

/-- Definitional unfolding of `hardyProdBox`. -/
theorem hardyProdBox_def (K : ℕ) (hK : 2 ≤ K) (t : ℝ) :
    hardyProdBox K hK t = fun a x ↦ ∏ k : Fin (K - 1),
      hardyBox t ![a ⟨0, by omega⟩ k, a ⟨k.1 + 1, by omega⟩]
                 ![x ⟨0, by omega⟩ k, x ⟨k.1 + 1, by omega⟩] := by rfl

/-- Evaluation of `hardyProdBox`. -/
@[simp] theorem hardyProdBox_apply (K : ℕ) (hK : 2 ≤ K) (t : ℝ)
    (a x : ∀ i : Fin K, LiftedAlphabet K i) :
    hardyProdBox K hK t a x = ∏ k : Fin (K - 1),
      hardyBox t ![a ⟨0, by omega⟩ k, a ⟨k.1 + 1, by omega⟩]
                 ![x ⟨0, by omega⟩ k, x ⟨k.1 + 1, by omega⟩] := by rfl

private def eraseBitEquiv {n : ℕ} (k : Fin n) :
    (Fin n → Fin 2) ≃ Fin 2 × ({m : Fin n // m ≠ k} → Fin 2) where
  toFun a := (a k, fun m ↦ a m.1)
  invFun p m := if hm : m = k then p.1 else p.2 ⟨m, hm⟩
  left_inv a := funext fun m ↦ by by_cases hm : m = k <;> simp [hm]
  right_inv p := Prod.ext (by simp) (funext fun m ↦ by simp [m.2])

/-- Proportionality of `Q_k^{P^*}` to `hardyBox t` (`Appendix C`, lines 647–662). -/
theorem liftedBipartite_hardyProdBox {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (k : Fin (K - 1))
    (u v p q : Fin 2) :
    liftedBipartite K (by omega) (hardyProdBox K hK t) k ![u, v] ![p, q] =
      (hardyBox t ![0, 0] ![0, 0] + hardyBox t ![1, 0] ![0, 0]) ^ (K - 2) *
        hardyBox t ![u, v] ![p, q] := by
  rw [liftedBipartite_eval, ← Equiv.sum_comp (eraseBitEquiv k).symm, Fintype.sum_prod_type]
  rw [univ_sum_eq_single u _ fun u' hu' ↦ Finset.sum_eq_zero fun f _ ↦ by simp [eraseBitEquiv, hu']]
  have hinner : ∀ f : {m : Fin (K - 1) // m ≠ k} → Fin 2,
      (if (eraseBitEquiv k).symm (u, f) k = u then
        hardyProdBox K hK t (liftedOutputTuple K k ((eraseBitEquiv k).symm (u, f)) v)
          (liftedInputTuple K k p q) else 0) =
      hardyBox t ![u, v] ![p, q] *
        ∏ m : {m : Fin (K - 1) // m ≠ k}, hardyBox t ![f m, 0] ![0, 0] := fun f ↦ by
    have hbit : (eraseBitEquiv k).symm (u, f) k = u := by simp [eraseBitEquiv]
    simp only [hbit, ↓reduceIte, hardyProdBox_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    · simp [hbit]
    · have her : Finset.univ.erase k =
          Finset.univ.map (Function.Embedding.subtype fun m : Fin (K - 1) ↦ m ≠ k) := by
        ext m; simp [Finset.mem_erase]
      rw [her, Finset.prod_map]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hm1 : (eraseBitEquiv k).symm (u, f) m.1 = f m := by simp [eraseBitEquiv, m.2]
      have hm2 : m.1.1 ≠ k.1 := fun h ↦ m.2 (Fin.ext h)
      rw [liftedOutputTuple_succ, liftedInputTuple_succ]
      simp [hm1, hm2, m.2]
  simp_rw [hinner, ← Finset.mul_sum]; rw [mul_comm (hardyBox t ![u, v] ![p, q]) _]; congr 1
  rw [← Fintype.prod_sum (fun (_ : {m : Fin (K - 1) // m ≠ k}) (b : Fin 2) ↦
    hardyBox t ![b, 0] ![0, 0])]
  simp only [Fin.sum_univ_two, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_unique]
  rw [show K - 1 - 1 = K - 2 from by omega]

/-- **Lemma B.2 (`\label{lem_B2}`, Eq. `\label{this_dist}` / line 635)**:
`I_K(∏_{k=2}^K P_H(a_1^k, a_k | x_1^k, x_k)) = p(t)^{K - 1}`. -/
theorem liftedWitness_hardyProdBox {K : ℕ} (hK : 2 ≤ K) {t : ℝ} (ht0 : 0 ≤ t) :
    liftedWitness K (by omega) (hardyProdBox K hK t) = (hardyProb t) ^ (K - 1) := by
  rw [liftedWitness_eq_zero_zero_of_proportional hK _ (hardyBox t)
    (fun _ ↦ (hardyBox t ![0, 0] ![0, 0] + hardyBox t ![1, 0] ![0, 0]) ^ (K - 2))
    (fun k u v p q ↦ liftedBipartite_hardyProdBox hK t k u v p q)
    (hardyBox_zero_one ht0) (hardyBox_one_zero ht0) (hardyBox_one_one ht0)]
  simp [hardyProdBox_apply, hardyBox_zero_zero ht0]

/-- Strict positivity `I_K(hardyProdBox K hK t) > 0` for `0 < t < 1`. -/
theorem liftedWitness_hardyProdBox_pos {K : ℕ} (hK : 2 ≤ K) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < liftedWitness K (by omega) (hardyProdBox K hK t) := by
  rw [liftedWitness_hardyProdBox hK ht0.le]; exact pow_pos (hardyProb_pos ht0 ht1) _

end AppendixCLemmas

/-! ### 2. Proposition 1: Multi-copy Quantum GMNL Superactivation -/

section Proposition1

/-- `(K - 1)`-copy AND-wired quantum box `P' = ℱ[P, ..., P]`
(`Section 4`, Eq. `\label{and_wiring}`). -/
def hardyWiredBox (K : ℕ) (hK : 2 ≤ K) (t : ℝ) :
    Behaviour (LiftedAlphabet K) (LiftedAlphabet K) :=
  multiCopyAndWiring (K - 1) (fun _ ↦ hardyFamilyBox K hK t)

/-- Definitional unfolding of `hardyWiredBox`. -/
theorem hardyWiredBox_def (K : ℕ) (hK : 2 ≤ K) (t : ℝ) :
    hardyWiredBox K hK t = multiCopyAndWiring (K - 1) (fun _ ↦ hardyFamilyBox K hK t) := by rfl

/-- `hardyWiredBox K hK t` is quantum-realizable (`𝒬_K`). -/
theorem isQuantumBehaviour_hardyWiredBox.{u} {K : ℕ} (hK : 2 ≤ K) (t : ℝ) :
    IsQuantumBehaviour.{u} (hardyWiredBox K hK t) :=
  isQuantumBehaviour_multiCopyAndWiring.{u} (K - 1) _
    (fun _ ↦ isQuantumBehaviour_hardyFamilyBox.{u} hK t)

/-- `hardyWiredBox K hK t` is non-signalling (`𝒩𝒮_K`). -/
theorem isNonSignalling_hardyWiredBox {K : ℕ} (hK : 2 ≤ K) (t : ℝ) :
    IsNonSignalling (hardyWiredBox K hK t) :=
  isNonSignalling_multiCopyAndWiring (K - 1) _ (fun _ ↦ isNonSignalling_hardyFamilyBox hK t)

private lemma hardyComponentTerm_eq_zero_of_not_surj {K : ℕ} (hK : 2 ≤ K) (t : ℝ)
    (ks : Fin (K - 1) → Fin (K - 1)) (hnsurj : ¬ Function.Surjective ks) :
    liftedWitness K (by omega)
      (multiCopyAndWiring (K - 1) (fun ℓ ↦ hardyFamilyComponent K hK t (ks ℓ))) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (K - 1), ∀ ℓ : Fin (K - 1), ks ℓ ≠ j := by
    simpa [Function.Surjective] using hnsurj
  refine liftedWitness_eq_zero_of_support_one hK j fun a x hne ↦ ?_
  rw [multiCopyAndWiring_def]
  refine Finset.sum_eq_zero fun as _ ↦ ?_
  split_ifs with ha
  · rcases hne with hne0 | hne1
    · have hne_all : ¬ ∀ ℓ : Fin (K - 1), as ℓ ⟨0, by omega⟩ j = 1 := fun hall ↦ hne0 <| by
        have ha0 : (a ⟨0, by omega⟩ : Fin (K - 1) → Fin 2) j =
            (∏ ℓ, as ℓ ⟨0, by omega⟩ : LiftedAlphabet K ⟨0, by omega⟩) j :=
          congrFun (congrFun ha ⟨0, by omega⟩) j
        rw [ha0, lifted_prod_zero]; exact Finset.prod_eq_one fun ℓ _ ↦ hall ℓ
      push Not at hne_all; obtain ⟨ℓ₀, hℓ₀⟩ := hne_all
      refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
      rw [hardyFamilyComponent_apply]
      split_ifs with hall
      · exact absurd (hall j (hj ℓ₀).symm).1 hℓ₀
      · rfl
    · have hne_all : ¬ ∀ ℓ : Fin (K - 1), as ℓ ⟨j.1 + 1, by omega⟩ = 1 := fun hall ↦ hne1 <| by
        have ha1 := congrFun ha ⟨j.1 + 1, by omega⟩
        rw [ha1]; exact Finset.prod_eq_one fun ℓ _ ↦ hall ℓ
      push Not at hne_all; obtain ⟨ℓ₀, hℓ₀⟩ := hne_all
      refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
      rw [hardyFamilyComponent_apply]
      split_ifs with hall
      · exact absurd (hall j (hj ℓ₀).symm).2 hℓ₀
      · rfl
  · rfl

private lemma hardyComponentTerm_eq_hardyProdBox_of_perm {K : ℕ} (hK : 2 ≤ K) (t : ℝ)
    (σ : Equiv.Perm (Fin (K - 1))) :
    multiCopyAndWiring (K - 1) (fun ℓ ↦ hardyFamilyComponent K hK t (σ ℓ)) =
      hardyProdBox K hK t := by
  ext a x; rw [multiCopyAndWiring_def, hardyProdBox_apply]
  let asStar : Fin (K - 1) → ∀ i : Fin K, LiftedAlphabet K i := fun ℓ i ↦ match i with
    | ⟨0, _⟩ => fun m ↦ if m = σ ℓ then a ⟨0, by omega⟩ m else 1
    | ⟨m + 1, hm⟩ => if (⟨m, by omega⟩ : Fin (K - 1)) = σ ℓ then a ⟨m + 1, hm⟩ else 1
  have haStar_eq : a = (fun i ↦ ∏ ℓ : Fin (K - 1), asStar ℓ i) := by
    ext i; rcases i with ⟨_ | m, hm⟩
    · refine funext (α := Fin (K - 1)) fun k ↦ ?_
      rw [lifted_prod_zero, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm k))]
      have htail : (∏ ℓ ∈ Finset.univ.erase (σ.symm k), asStar ℓ ⟨0, hm⟩ k) = 1 :=
        Finset.prod_eq_one fun ℓ hℓ ↦ by
          have hne : k ≠ σ ℓ := fun h ↦ Finset.ne_of_mem_erase hℓ (σ.symm_apply_eq.mpr h).symm
          simp [asStar, hne]
      simp [asStar, htail]
    · have hpow : (∏ ℓ : Fin (K - 1), asStar ℓ ⟨m + 1, hm⟩) = a ⟨m + 1, hm⟩ := by
        let k : Fin (K - 1) := ⟨m, by omega⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ asStar ℓ ⟨m + 1, hm⟩)
          (Finset.mem_univ (σ.symm k))]
        have htail : (∏ ℓ ∈ Finset.univ.erase (σ.symm k), asStar ℓ ⟨m + 1, hm⟩) = 1 :=
          Finset.prod_eq_one fun ℓ hℓ ↦ by
            have hne : k ≠ σ ℓ := fun h ↦ Finset.ne_of_mem_erase hℓ (σ.symm_apply_eq.mpr h).symm
            simp [asStar, k, hne]
        rw [htail, mul_one]; simp [asStar, k]
      exact hpow.symm
  rw [univ_sum_eq_single asStar _ fun as has ↦ ?_]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd haStar_eq h]
    have hfac : ∀ ℓ : Fin (K - 1), hardyFamilyComponent K hK t (σ ℓ) (asStar ℓ) x =
        hardyBox t ![a ⟨0, by omega⟩ (σ ℓ), a ⟨(σ ℓ).1 + 1, by omega⟩]
                   ![x ⟨0, by omega⟩ (σ ℓ), x ⟨(σ ℓ).1 + 1, by omega⟩] := fun ℓ ↦ by
      rw [hardyFamilyComponent_apply]
      have hcond : ∀ m : Fin (K - 1), m ≠ σ ℓ →
          asStar ℓ ⟨0, by omega⟩ m = 1 ∧ asStar ℓ ⟨m.1 + 1, by omega⟩ = 1 :=
        fun m hm ↦ ⟨by simp [asStar, hm], by simp [asStar, hm]⟩
      split_ifs with hc
      · congr 1; funext j; fin_cases j
        · simp [asStar]
        · simp [asStar]; rfl
      · exact absurd hcond hc
    simp_rw [hfac]
    exact Equiv.prod_comp σ fun k ↦
      hardyBox t ![a ⟨0, by omega⟩ k, a ⟨k.1 + 1, by omega⟩]
                 ![x ⟨0, by omega⟩ k, x ⟨k.1 + 1, by omega⟩]
  · split_ifs with ha
    · by_contra hnz
      have hsupp : ∀ ℓ (m : Fin (K - 1)), m ≠ σ ℓ →
          as ℓ ⟨0, by omega⟩ m = 1 ∧ as ℓ ⟨m.1 + 1, by omega⟩ = 1 := fun ℓ m hm ↦ by
        by_contra hnot; apply hnz; refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
        rw [hardyFamilyComponent_apply]
        split_ifs with hall
        · exact absurd (hall m hm) hnot
        · rfl
      apply has; ext ℓ i; rcases i with ⟨_ | m, hm⟩
      · refine funext (α := Fin (K - 1)) fun k ↦ ?_
        by_cases hk : k = σ ℓ
        · subst hk
          have ha0 : (a ⟨0, by omega⟩ : Fin (K - 1) → Fin 2) (σ ℓ) =
              (∏ ℓ', as ℓ' ⟨0, by omega⟩ : LiftedAlphabet K ⟨0, by omega⟩) (σ ℓ) :=
            congrFun (congrFun ha ⟨0, by omega⟩) (σ ℓ)
          rw [lifted_prod_zero] at ha0
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)] at ha0
          have htail : (∏ ℓ' ∈ Finset.univ.erase ℓ, as ℓ' ⟨0, by omega⟩ (σ ℓ)) = 1 :=
            Finset.prod_eq_one fun ℓ' hℓ' ↦
              (hsupp ℓ' (σ ℓ) (fun h ↦ Finset.ne_of_mem_erase hℓ' (σ.injective h).symm)).1
          rw [htail, mul_one] at ha0; simp [asStar, ha0]
        · simpa [asStar, hk] using (hsupp ℓ k hk).1
      · by_cases hk : (⟨m, by omega⟩ : Fin (K - 1)) = σ ℓ
        · have ha1 := congrFun ha ⟨m + 1, hm⟩
          rw [← Finset.mul_prod_erase Finset.univ
            (fun ℓ' ↦ as ℓ' ⟨m + 1, hm⟩) (Finset.mem_univ ℓ)] at ha1
          have htail : (∏ ℓ' ∈ Finset.univ.erase ℓ, as ℓ' ⟨m + 1, hm⟩) = 1 :=
            Finset.prod_eq_one fun ℓ' hℓ' ↦ (hsupp ℓ' ⟨m, by omega⟩ fun h ↦
              Finset.ne_of_mem_erase hℓ' (σ.injective (hk.symm.trans h)).symm).2
          rw [htail, mul_one] at ha1; simp [asStar, hk, ha1]
        · simpa [asStar, hk] using (hsupp ℓ ⟨m, by omega⟩ hk).2
    · rfl

/-- Exact witness value for `hardyWiredBox` (`Appendix C`, Eq. `\label{r1ap}`):
`I_K(P') = ((K - 1)! / (K - 1)^{K - 1}) * p(t)^{K - 1}`. -/
theorem liftedWitness_hardyWiredBox {K : ℕ} (hK : 3 ≤ K) {t : ℝ} (ht0 : 0 ≤ t) :
    liftedWitness K (by omega) (hardyWiredBox K (by omega) t) =
      ((Nat.factorial (K - 1) : ℝ) / ((K - 1 : ℕ) ^ (K - 1) : ℝ)) * (hardyProb t) ^ (K - 1) := by
  have hlin : hardyWiredBox K (by omega) t = fun a x ↦
      ∑ ks : Fin (K - 1) → Fin (K - 1), (1 / ((K - 1 : ℕ) ^ (K - 1) : ℝ)) *
        multiCopyAndWiring (K - 1) (fun ℓ ↦ hardyFamilyComponent K (by omega) t (ks ℓ)) a x := by
    rw [hardyWiredBox_def, hardyFamilyBox_eq_convexComb,
      multiCopyAndWiring_linear (fun _ _ ↦ (1 / ((K - 1 : ℕ) : ℝ)))
        (fun _ k ↦ hardyFamilyComponent K (by omega) t k)]
    ext a x; refine Finset.sum_congr rfl fun ks _ ↦ ?_
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let eKs := Fintype.equivFin (Fin (K - 1) → Fin (K - 1))
  have hlin' : hardyWiredBox K (by omega) t = fun a x ↦
      ∑ l : Fin (Fintype.card (Fin (K - 1) → Fin (K - 1))), (1 / ((K - 1 : ℕ) ^ (K - 1) : ℝ)) *
        multiCopyAndWiring (K - 1)
          (fun ℓ ↦ hardyFamilyComponent K (by omega) t (eKs.symm l ℓ)) a x := by
    ext a x; rw [hlin]; exact (Equiv.sum_comp eKs.symm _).symm
  rw [hlin', liftedWitness_linear, Equiv.sum_comp eKs.symm (fun ks ↦
    (1 / ((K - 1 : ℕ) ^ (K - 1) : ℝ)) * liftedWitness K (by omega)
      (multiCopyAndWiring (K - 1) (fun ℓ ↦ hardyFamilyComponent K (by omega) t (ks ℓ))))]
  have hterm : ∀ ks : Fin (K - 1) → Fin (K - 1),
      (1 / ((K - 1 : ℕ) ^ (K - 1) : ℝ)) * liftedWitness K (by omega)
        (multiCopyAndWiring (K - 1) (fun ℓ ↦ hardyFamilyComponent K (by omega) t (ks ℓ))) =
      if Function.Bijective ks then
        (1 / ((K - 1 : ℕ) ^ (K - 1) : ℝ)) * (hardyProb t) ^ (K - 1) else 0 := fun ks ↦ by
    by_cases hbij : Function.Bijective ks
    · simp only [hbij, ↓reduceIte]
      have heq := hardyComponentTerm_eq_hardyProdBox_of_perm (by omega) t
        (Equiv.ofBijective ks hbij)
      change _ * liftedWitness K (by omega)
        (multiCopyAndWiring (K - 1) fun ℓ ↦
          hardyFamilyComponent K (by omega) t ((Equiv.ofBijective ks hbij) ℓ)) = _
      rw [heq, liftedWitness_hardyProdBox (by omega) ht0]
    · simp only [hbij, ↓reduceIte]
      have hnsurj : ¬ Function.Surjective ks :=
        fun hs ↦ hbij ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
      rw [hardyComponentTerm_eq_zero_of_not_surj (by omega) t ks hnsurj, mul_zero]
  simp_rw [hterm, ← Finset.sum_filter]
  have hbij : (∑ ks ∈ Finset.univ.filter (Function.Bijective : (Fin (K - 1) → Fin (K - 1)) → Prop),
      (1 / ((K - 1 : ℕ) ^ (K - 1) : ℝ)) * (hardyProb t) ^ (K - 1)) =
      ∑ _ : Equiv.Perm (Fin (K - 1)),
        (1 / ((K - 1 : ℕ) ^ (K - 1) : ℝ)) * (hardyProb t) ^ (K - 1) :=
    (Finset.sum_bij (fun (σ : Equiv.Perm (Fin (K - 1))) _ ↦ (σ : Fin (K - 1) → Fin (K - 1)))
      (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
      (fun _ _ _ _ h ↦ Equiv.coe_fn_injective h)
      (fun ks hks ↦ ⟨Equiv.ofBijective ks (Finset.mem_filter.mp hks).2, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `Section 4` `K = 3` witness evaluation (`line 370`): `I_3(P') = (1 / 2) p(t)^2`. -/
theorem liftedWitness_hardyWiredBox_three (t : ℝ) (ht0 : 0 ≤ t) :
    liftedWitness 3 (by decide) (hardyWiredBox 3 (by decide) t) =
      (1 / 2 : ℝ) * (hardyProb t) ^ 2 := by
  rw [liftedWitness_hardyWiredBox (by decide) ht0]; norm_num

/-- Strict positivity `I_K(hardyWiredBox K hK t) > 0` (`3 ≤ K`, `0 < t < 1`). -/
theorem liftedWitness_hardyWiredBox_pos {K : ℕ} (hK : 3 ≤ K) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < liftedWitness K (by omega) (hardyWiredBox K (by omega) t) := by
  rw [liftedWitness_hardyWiredBox hK ht0.le]
  have hfac : 0 < (Nat.factorial (K - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow : 0 < ((K - 1 : ℕ) ^ (K - 1) : ℝ) := pow_pos (Nat.cast_pos.mpr (by omega)) _
  exact mul_pos (div_pos hfac hpow) (pow_pos (hardyProb_pos ht0 ht1) _)

/-- `hardyWiredBox K hK t` is genuinely multipartite nonlocal (`IsGMNL`, Proposition 1). -/
theorem isGMNL_hardyWiredBox {K : ℕ} (hK : 3 ≤ K) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IsGMNL (hardyWiredBox K (by omega) t) :=
  isGMNL_of_liftedWitness_pos (by omega) (isNonSignalling_hardyWiredBox (by omega) t)
    (liftedWitness_hardyWiredBox_pos hK ht0 ht1)

/-- **Proposition 1 (`\label{prop1}`, multi-copy quantum GMNL superactivation)**: for every
`K ≥ 3` and `0 < t < 1`, `hardyFamilyBox` is quantum-realizable, `(K - 1)`-separable, and
biseparable, while wiring `K - 1` copies via `multiCopyAndWiring` produces a quantum box
`hardyWiredBox` satisfying `I_K(P') = ((K - 1)! / (K - 1)^{K - 1}) p(t)^{K - 1} > 0` and
`IsGMNL P'`. -/
theorem proposition1_quantum_superactivation.{u} {K : ℕ} (hK : 3 ≤ K) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    let P := hardyFamilyBox K (by omega) t
    let P' := hardyWiredBox K (by omega) t
    IsQuantumBehaviour.{u} P ∧ IsKMinusOneSeparableNS P ∧ IsBiseparableNS P ∧
    IsQuantumBehaviour.{u} P' ∧
    liftedWitness K (by omega) P' =
      ((Nat.factorial (K - 1) : ℝ) / ((K - 1 : ℕ) ^ (K - 1) : ℝ)) * (hardyProb t) ^ (K - 1) ∧
    IsGMNL P' :=
  ⟨isQuantumBehaviour_hardyFamilyBox.{u} (by omega) t,
   isKMinusOneSeparableNS_hardyFamilyBox (by omega) t, isBiseparableNS_hardyFamilyBox hK t,
   isQuantumBehaviour_hardyWiredBox.{u} (by omega) t,
   liftedWitness_hardyWiredBox hK ht0.le, isGMNL_hardyWiredBox hK ht0 ht1⟩

end Proposition1

/-! ### 3. Catalytic Superactivation Instantiations (`Appendix D` Eq. `(825)`, `Appendix E`) -/

section CatalyticHardyInstantiation

/-- **Appendix D (`Eq. (825)`, line 825)**: instantiating Proposition 2 on `hardyFamilyBox K hK t`
with `n = K - 1` copies, local deterministic box `P_* = 1`, `W = multiCopyAndCausalWiring`,
and lifted witness `I_K` yields a quantum biseparable catalyst `P_c` (`isQuantumBehaviour`,
`IsBiseparableNS`) recovered unchanged on the catalyst marginal (`P'_c = P_c`), and a target
marginal satisfying `I_K(P'_tar) = ((K - 1)! / (K - 1)^K) * p(t)^{K - 1} > 0` and `IsGMNL`. -/
theorem catalytic_hardyFamilyBox_general.{u} {K : ℕ} (hK : 3 ≤ K) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    let P := hardyFamilyBox K (by omega) t
    let n := K - 1
    let fStar : ∀ i : Fin K, LiftedAlphabet K i → LiftedAlphabet K i := fun _ _ ↦ 1
    let W := multiCopyAndCausalWiring n (LiftedAlphabet K) (LiftedAlphabet K)
    let P_c := catalystBox n P (detBehaviour fStar)
    let P_tot := catalyticTotal n (by omega) P fStar W
    IsQuantumBehaviour.{u} P_c ∧ IsBiseparableNS P_c ∧
    IsNonSignalling P_tot ∧
    (∀ xTar, catalyticCatalystMarginal P_tot xTar = P_c) ∧
    (∀ xCat, catalyticTargetMarginal P_tot xCat = fun a x ↦
      (1 / (n : ℝ)) * hardyWiredBox K (by omega) t a x +
      (((n : ℝ) - 1) / (n : ℝ)) * detBehaviour fStar a x) ∧
    (∀ xCat, liftedWitness K (by omega) (catalyticTargetMarginal P_tot xCat) =
      ((Nat.factorial n : ℝ) / ((n : ℝ) ^ K)) * (hardyProb t) ^ n) ∧
    (∀ xCat, 0 < liftedWitness K (by omega) (catalyticTargetMarginal P_tot xCat)) ∧
    (∀ xCat, IsGMNL (catalyticTargetMarginal P_tot xCat)) := by
  intro P n fStar W P_c P_tot
  have hP_q : IsQuantumBehaviour.{u} P := isQuantumBehaviour_hardyFamilyBox.{u} (by omega) t
  have hP_bisep : IsBiseparableNS P := isBiseparableNS_hardyFamilyBox hK t
  have hP_ns : IsNonSignalling P := isNonSignalling_hardyFamilyBox (by omega) t
  have hPc_q : IsQuantumBehaviour.{u} P_c :=
    isQuantumBehaviour_catalystBox.{u} (by omega) hP_q (isQuantumBehaviour_detBehaviour.{u} fStar)
  have hW : W.apply (fun _ ↦ P) = hardyWiredBox K (by omega) t := by
    rw [multiCopyAndCausalWiring_apply, hardyWiredBox_def]
  have hprop2 := proposition2_catalytic_superactivation (by omega) (n := n) (by omega)
    hP_bisep
    (fun i _ hGMNL ↦ ((isGMNL_iff _).mp hGMNL).2
      (isBiseparableNS_tensorPower_hardyFamilyBox hK t i))
    fStar W hW (liftedWitness K (by omega))
    (fun _ q Q _ _ ↦ liftedWitness_linear (by omega) q Q)
    (fun Q hQ ↦ liftedWitness_le_zero_of_isBiseparableNS (by omega) hQ)
    (liftedWitness_hardyWiredBox_pos hK ht0 ht1)
    (liftedWitness_detBehaviour_one (by omega))
  refine ⟨hPc_q, hprop2.1, isNonSignalling_catalyticTotal (by omega) hP_ns fStar W,
    hprop2.2.1, hprop2.2.2.1, fun xCat ↦ ?_, hprop2.2.2.2.2.1, hprop2.2.2.2.2.2⟩
  rw [hprop2.2.2.2.1 xCat, liftedWitness_hardyWiredBox hK ht0.le]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK_eq : K = n + 1 := by omega
  change (1 / (n : ℝ)) * (((n.factorial : ℝ) / ((n : ℝ) ^ n)) * hardyProb t ^ n) =
    (n.factorial : ℝ) / (n : ℝ) ^ K * hardyProb t ^ n
  rw [hK_eq, pow_succ]
  field_simp [hn_ne]

/-- **Appendix E (`\label{app:new_wiring}`, lines 828–903)**: for `K = 3`, the explicit 2-box
Boolean-register ordered wiring `appECatalyticWiring` applied to `P = hardyFamilyBox 3 _ t` and
`P_c = appECatalystBox P` satisfies `P_c ∈ 𝒬_3 ∩ 𝒩²_3`, preserves `𝒩𝒮_3`, recovers `P'_c = P_c`,
and yields `I_3(P'_tar) = (1 / 4) * p(t)^2 > 0` and `IsGMNL P'_tar`. -/
theorem catalytic_hardyFamilyBox_appendixE.{u} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let P := hardyFamilyBox 3 (by decide) t
    let P_c := appECatalystBox P
    let W := appECatalyticWiring (LiftedAlphabet 3) (LiftedAlphabet 3)
    let P_tot := W.apply P P_c
    let P_tar : ∀ _ : ∀ k, LiftedAlphabet 3 k,
        Behaviour (LiftedAlphabet 3) (LiftedAlphabet 3) :=
      fun xCat aTar xTar ↦ ∑ aCat : ∀ k, LiftedAlphabet 3 k × Fin 2,
        P_tot (fun k ↦ (aTar k, aCat k)) (fun k ↦ (xTar k, xCat k))
    let P'_c : ∀ _ : ∀ k, LiftedAlphabet 3 k,
        Behaviour (LiftedAlphabet 3) (fun k ↦ LiftedAlphabet 3 k × Fin 2) :=
      fun xTar aCat xCat ↦ ∑ aTar : ∀ k, LiftedAlphabet 3 k,
        P_tot (fun k ↦ (aTar k, aCat k)) (fun k ↦ (xTar k, xCat k))
    IsQuantumBehaviour.{u} P_c ∧ IsBiseparableNS P_c ∧
    IsNonSignalling P_tot ∧
    (∀ xTar, P'_c xTar = P_c) ∧
    (∀ xCat, P_tar xCat = fun aTar xTar ↦
      (1 / 2 : ℝ) * hardyWiredBox 3 (by decide) t aTar xTar +
      (1 / 2 : ℝ) * detBehaviour (fun _ _ ↦ (1 : LiftedAlphabet 3 _)) aTar xTar) ∧
    (∀ xCat, liftedWitness 3 (by decide) (P_tar xCat) = (1 / 4 : ℝ) * (hardyProb t) ^ 2) ∧
    (∀ xCat, 0 < liftedWitness 3 (by decide) (P_tar xCat)) ∧
    (∀ xCat, IsGMNL (P_tar xCat)) := by
  intro P P_c W P_tot P_tar P'_c
  have hx0 : ∀ (k : Fin 3) (u : LiftedAlphabet 3 k), (0 : Fin 2) • u = 0 := fun k u ↦ by
    fin_cases k <;> decide +revert
  have hx1 : ∀ (k : Fin 3) (u : LiftedAlphabet 3 k), (1 : Fin 2) • u = u := fun k u ↦ by
    fin_cases k <;> decide +revert
  have hP_q : IsQuantumBehaviour.{u} P := isQuantumBehaviour_hardyFamilyBox.{u} (by decide) t
  have hP_bisep : IsBiseparableNS P := isBiseparableNS_hardyFamilyBox (by decide) t
  have hP_ns : IsNonSignalling P := isNonSignalling_hardyFamilyBox (by decide) t
  have hmul : (mulOrderedWiring (LiftedAlphabet 3) (LiftedAlphabet 3)).apply P P =
      hardyWiredBox 3 (by decide) t := by
    rw [hardyWiredBox_def]
    have h1 : multiCopyAndWiring 1 (fun _ : Fin 1 ↦ P) = P := by
      ext b y
      rw [multiCopyAndWiring_def]
      let e1 : (Fin 1 → ∀ i, LiftedAlphabet 3 i) → ∀ i, LiftedAlphabet 3 i := fun f ↦ f 0
      let e : (Fin 1 → ∀ i, LiftedAlphabet 3 i) ≃ ∀ i, LiftedAlphabet 3 i :=
        ⟨e1, fun x _ ↦ x, fun f ↦ funext fun j ↦ by fin_cases j; rfl, fun _ ↦ rfl⟩
      rw [← Equiv.sum_comp e.symm]
      dsimp only [e, Equiv.coe_fn_symm_mk]
      rw [univ_sum_ite_eq (P := fun x ↦ b = fun i ↦ ∏ _ : Fin 1, x i) b _
        (by simp) (fun x hx ↦ by simp at hx; exact hx.symm)]
      simp
    have h2 : (mulOrderedWiring (LiftedAlphabet 3) (LiftedAlphabet 3)).apply P P =
        multiCopyAndWiring (3 - 1) (fun _ : Fin (3 - 1) ↦ P) := by
      simpa [h1] using (multiCopyAndWiring_succ 1 (fun _ : Fin 2 ↦ P)).symm
    exact h2
  have htar : ∀ xCat, P_tar xCat = fun aTar xTar ↦
      (1 / 2 : ℝ) * hardyWiredBox 3 (by decide) t aTar xTar +
      (1 / 2 : ℝ) * detBehaviour (fun _ _ ↦ (1 : LiftedAlphabet 3 _)) aTar xTar := fun xCat ↦ by
    rw [show P_tar xCat = _ from
      appECatalyticWiring_targetMarginal_eq hx0 hx1 hx0 hx1 hP_ns.isBehaviour xCat, hmul]
  have hIval : ∀ xCat,
      liftedWitness 3 (by decide) (P_tar xCat) = (1 / 4 : ℝ) * (hardyProb t) ^ 2 := fun xCat ↦ by
    have hconv : P_tar xCat = fun a x ↦
        ∑ l : Fin 2, ![(1 / 2 : ℝ), 1 / 2] l *
          ![hardyWiredBox 3 (by decide) t,
            detBehaviour (fun _ _ ↦ (1 : LiftedAlphabet 3 _))] l a x := by
      ext a x; rw [htar xCat, Fin.sum_univ_two]; rfl
    rw [hconv, liftedWitness_linear, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      liftedWitness_hardyWiredBox_three t ht0.le,
      liftedWitness_detBehaviour_one (K := 3) (by decide)]
    ring
  have hIpos : ∀ xCat, 0 < liftedWitness 3 (by decide) (P_tar xCat) := fun xCat ↦ by
    rw [hIval xCat]
    exact mul_pos (by norm_num) (sq_pos_of_pos (hardyProb_pos ht0 ht1))
  refine ⟨isQuantumBehaviour_appECatalystBox.{u} hP_q,
    isBiseparableNS_appECatalystBox (by decide) hP_bisep,
    isNonSignalling_appECatalyticWiring hx0 hx1 hx0 hx1 hP_ns,
    fun xTar ↦ appECatalyticWiring_catalystMarginal_eq hx0 hx1 hx0 hx1 hP_ns xTar,
    htar, hIval, hIpos, fun xCat ↦ isGMNL_of_liftedWitness_pos (by decide) ?_ (hIpos xCat)⟩
  rw [show P_tar xCat = fun a x ↦
      (1 / 2 : ℝ) * hardyWiredBox 3 (by decide) t a x +
      (1 / 2 : ℝ) * detBehaviour (fun _ _ ↦ (1 : LiftedAlphabet 3 _)) a x from htar xCat]
  have hconv : (fun a x ↦
      (1 / 2 : ℝ) * hardyWiredBox 3 (by decide) t a x +
      (1 / 2 : ℝ) * detBehaviour (fun _ _ ↦ (1 : LiftedAlphabet 3 _)) a x) =
      fun a x ↦ ∑ l : Fin 2, ![(1 / 2 : ℝ), 1 / 2] l *
        ![hardyWiredBox 3 (by decide) t,
          detBehaviour (fun _ _ ↦ (1 : LiftedAlphabet 3 _))] l a x := by
    ext a x; rw [Fin.sum_univ_two]; rfl
  rw [hconv]
  exact isNonSignalling_convexComb _ _ (fun l ↦ by fin_cases l <;> norm_num)
    (by rw [Fin.sum_univ_two]; norm_num) fun l ↦ by
      fin_cases l
      · exact isNonSignalling_hardyWiredBox (by decide) t
      · exact isNonSignalling_detBehaviour _

end CatalyticHardyInstantiation

end Papers.arxiv_2609_07380
