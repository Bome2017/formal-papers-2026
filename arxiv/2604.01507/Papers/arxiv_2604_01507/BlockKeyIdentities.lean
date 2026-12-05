module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "The Quantum Walk
   Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Order",
   arXiv:2604.01507 (v1), https://arxiv.org/abs/2604.01507. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.QuadraticResidue
public import Papers.arxiv_2604_01507.BlockDecomposition

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Paley Strongly Regular Graphs, Grover Coin Spectrum, and Key Fourier Identities

Formalizes the parity and Paley strongly regular graph foundations, Remark 2.5, Proposition 4.1
(`\label{prop:key}` with its `Paley(17)` counterexample
and repaired identity), Remark 4.2 on `S^(j)|φ_j⟩`, and Lemma 4.3 of
`arXiv:2604.01507v1` under standard Lean axioms:

1. **Paley strongly regular graphs and parity**: `three_le_prime_of_isSymmLoopless`,
   `neg_ne_self_of_isSymmLoopless`, `even_card_of_isSymmLoopless`,
   `isSymmLoopless_quadResidues`, `circulantGraph_quadResidues_isSRGWith` (for every prime
   `p ≡ 1 [MOD 4]`), and concrete specializations `paley13Set`/`isSRGWith_paley13` and
   `paley17Set`/`isSRGWith_paley17`.
2. **Grover coin spectrum (Remark 2.5) and basis vectors**: `ketVPlus`,
   `ketPhi`, normalization `inner_ketVPlus_self`, `inner_ketPhi_self`, overlap
   `inner_ketVPlus_ketPhi`, eigenspace action `toEuclideanLin_groverCoinMatrix_ketVPlus` and
   `toEuclideanLin_groverCoinMatrix_of_ortho`, and `charpoly_groverCoinMatrix`.
3. **Key inner product identities and shift action**:
   `toEuclideanLin_shiftBlock_apply`, `toEuclideanLin_shiftBlock_ketPhi_apply`,
   `toEuclideanLin_shiftBlock_ketPhi`, `inner_ketVPlus_shiftBlock_ketVPlus`
   (the repaired identity `⟨v_+ | S^(j) | v_+⟩ = A_hat(j) / k`),
   `inner_ketPhi_shiftBlock_ketPhi` (`⟨φ_j | S^(j) | φ_j⟩ = A_hat(3j) / k`), and the `Paley(17)`
   counterexample `counterexample_prop_key_paley17` refuting `⟨φ_j | S^(j) | φ_j⟩ = A_hat(j) / k`.
4. **Linear independence**: `linearIndependent_ketPhi_shiftBlock_ketVPlus`,
   `finrank_span_ketPhi_shiftBlock_ketVPlus_eq_two`, and
   `finrank_span_ketPhi_shiftBlock_ketVPlus_eq_two_of_isSRGWith`.

## Main declarations

- `Papers.arxiv_2604_01507.even_card_of_isSymmLoopless`,
  `Papers.arxiv_2604_01507.isSymmLoopless_quadResidues`,
  `Papers.arxiv_2604_01507.circulantGraph_quadResidues_isSRGWith`.
- `Papers.arxiv_2604_01507.paley13Set`, `Papers.arxiv_2604_01507.isSRGWith_paley13`,
  `Papers.arxiv_2604_01507.paley17Set`, `Papers.arxiv_2604_01507.isSRGWith_paley17`.
- `Papers.arxiv_2604_01507.ketVPlus`, `Papers.arxiv_2604_01507.ketPhi`,
  `Papers.arxiv_2604_01507.toEuclideanLin_groverCoinMatrix_ketVPlus`,
  `Papers.arxiv_2604_01507.toEuclideanLin_groverCoinMatrix_of_ortho`,
  `Papers.arxiv_2604_01507.charpoly_groverCoinMatrix`.
- `Papers.arxiv_2604_01507.toEuclideanLin_shiftBlock_apply`,
  `Papers.arxiv_2604_01507.toEuclideanLin_shiftBlock_ketPhi_apply`,
  `Papers.arxiv_2604_01507.toEuclideanLin_shiftBlock_ketPhi`,
  `Papers.arxiv_2604_01507.inner_ketVPlus_shiftBlock_ketVPlus`,
  `Papers.arxiv_2604_01507.inner_ketPhi_shiftBlock_ketPhi`,
  `Papers.arxiv_2604_01507.counterexample_prop_key_paley17`.
- `Papers.arxiv_2604_01507.linearIndependent_ketPhi_shiftBlock_ketVPlus`,
  `Papers.arxiv_2604_01507.finrank_span_ketPhi_shiftBlock_ketVPlus_eq_two`,
  `Papers.arxiv_2604_01507.finrank_span_ketPhi_shiftBlock_ketVPlus_eq_two_of_isSRGWith`.

## Source correspondence

Corresponds to Remark 2.5, Proposition 4.1,
Remark 4.2, and Lemma 4.3 of `arXiv:2604.01507v1`:
- Remark 2.5: `ketVPlus`, `toEuclideanLin_groverCoinMatrix_ketVPlus`,
  `toEuclideanLin_groverCoinMatrix_of_ortho`, `charpoly_groverCoinMatrix`.
- Proposition 4.1 and Remark 4.2: `ketPhi`, `inner_ketVPlus_ketPhi`,
  `toEuclideanLin_shiftBlock_apply`, `toEuclideanLin_shiftBlock_ketPhi_apply`,
  `toEuclideanLin_shiftBlock_ketPhi`, `inner_ketVPlus_shiftBlock_ketVPlus`,
  `inner_ketPhi_shiftBlock_ketPhi`, `counterexample_prop_key_paley17`.
- Lemma 4.3: `linearIndependent_ketPhi_shiftBlock_ketVPlus`,
  `finrank_span_ketPhi_shiftBlock_ketVPlus_eq_two`,
  `finrank_span_ketPhi_shiftBlock_ketVPlus_eq_two_of_isSRGWith`.

## Formalization Notes

See `README.md#formalization-notes` (item 2 for Proposition 4.1).
-/

public section

open Finset Matrix Polynomial
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2604_01507

/-! ### 1. Parity, Character Helpers, and Paley Strongly Regular Graphs -/

section PaleyAndHelpers

private lemma starRingEnd_stdAddChar (p : ℕ) [NeZero p] (x : ZMod p) :
    starRingEnd ℂ (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj]
  have hinv : (ZMod.toCircle x)⁻¹ = ZMod.toCircle (-x) :=
    inv_eq_of_mul_eq_one_right (by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one])
  rw [hinv]

private lemma starRingEnd_inv_sqrt_nat (n : ℕ) :
    starRingEnd ℂ (((Real.sqrt n : ℝ) : ℂ)⁻¹) = ((Real.sqrt n : ℝ) : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.conj_ofReal]

private lemma inv_sqrt_mul_inv_sqrt (n : ℕ) :
    ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((Real.sqrt n : ℝ) : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
    Complex.ofReal_natCast]

private lemma stdAddChar_pow_eq_one {p : ℕ} [NeZero p] (t : ZMod p) :
    (ZMod.stdAddChar t : ℂ) ^ p = 1 := by
  have hpz : p • t = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hc : (ZMod.toCircle t) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, hpz, AddChar.map_zero_eq_one]
  simpa [ZMod.stdAddChar_apply] using congrArg (fun u : Circle ↦ (u : ℂ)) hc

private lemma stdAddChar_ne_one_of_ne_zero {p : ℕ} [NeZero p] {t : ZMod p} (ht : t ≠ 0) :
    (ZMod.stdAddChar t : ℂ) ≠ 1 := by
  intro h1
  apply ZMod.isPrimitive_stdAddChar p ht
  ext y
  simp only [AddChar.mulShift_apply, one_apply]
  have hy : y * t = y.val • t := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [mul_comm t y, hy, AddChar.map_nsmul_eq_pow, h1, one_pow]

/-- If a prime `p` admits a symmetric loopless subset `S : Finset (ZMod p)` with `2 ≤ S.card`,
then `2 < p`. -/
theorem three_le_prime_of_isSymmLoopless {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card) : 2 < p := by
  have hsub : S ⊆ Finset.univ.erase (0 : ZMod p) :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ S, hS.1⟩
  have hle : S.card ≤ (Finset.univ.erase (0 : ZMod p)).card := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hle
  omega

/-- For an odd prime `p` (`2 < p`) and symmetric loopless `S : Finset (ZMod p)`, every element
`s ∈ S` satisfies `-s ≠ s`. -/
theorem neg_ne_self_of_isSymmLoopless {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {S : Finset (ZMod p)} (hS : IsSymmLoopless p S) {s : ZMod p} (hs : s ∈ S) : -s ≠ s := by
  intro hneg
  have h2s : (2 : ZMod p) * s = 0 := by
    calc (2 : ZMod p) * s = s + s := two_mul s
      _ = -s + s := by nth_rw 1 [hneg]
      _ = 0 := neg_add_cancel s
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    rcases (Nat.dvd_prime Fact.out).mp hdvd with h | h <;> omega
  have hs0 : s = 0 := (mul_eq_zero.mp h2s).resolve_left h2ne
  exact hS.1 (hs0 ▸ hs)

/-- For an odd prime `p` (`2 < p`) and symmetric loopless `S : Finset (ZMod p)`, `S.card` is
even. -/
theorem even_card_of_isSymmLoopless {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {S : Finset (ZMod p)} (hS : IsSymmLoopless p S) : Even S.card := by
  let Spos : Finset (ZMod p) := S.filter fun s ↦ s.val < (-s).val
  let Sneg : Finset (ZMod p) := S.filter fun s ↦ (-s).val < s.val
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_filter]
    intro s _ h1 h2
    omega
  have hunion : Spos ∪ Sneg = S := by
    ext s
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    · intro hs
      have hne : s.val ≠ (-s).val := fun h ↦
        neg_ne_self_of_isSymmLoopless hp2 hS hs (ZMod.val_injective p h).symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hs, hlt⟩
      · exact Or.inr ⟨hs, hgt⟩
  have hcard_eq : Spos.card = Sneg.card := by
    refine Finset.card_bij (fun s _ ↦ -s) (fun s hs ↦ ?_)
      (fun s₁ _ s₂ _ h ↦ neg_inj.mp h) (fun s hs ↦ ?_)
    · simp only [Spos, Sneg, Finset.mem_filter, neg_neg] at hs ⊢
      exact ⟨hS.2 s hs.1, hs.2⟩
    · simp only [Spos, Sneg, Finset.mem_filter] at hs ⊢
      exact ⟨-s, ⟨hS.2 s hs.1, by simpa only [neg_neg] using hs.2⟩, neg_neg s⟩
  have hcard : S.card = 2 * Spos.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq, two_mul]
  exact ⟨Spos.card, by omega⟩

private lemma circulantGraph_isSRGWith_of_forall {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) [DecidableRel (SimpleGraph.circulantGraph (S : Set (ZMod p))).Adj]
    {ℓ μ : ℕ}
    (hcn : ∀ d : ZMod p, d ≠ 0 →
      (S.filter fun s ↦ s - d ∈ S).card = if d ∈ S then ℓ else μ) :
    (SimpleGraph.circulantGraph (S : Set (ZMod p))).IsSRGWith p S.card ℓ μ := by
  let G := SimpleGraph.circulantGraph (S : Set (ZMod p))
  have hcommon : ∀ u v : ZMod p, u ≠ v →
      Fintype.card (G.commonNeighbors u v) = if v - u ∈ S then ℓ else μ := by
    intro u v huv
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    rw [← hcn (v - u) hvu,
      Fintype.card_of_subtype (Finset.univ.filter fun w : ZMod p ↦ w ∈ G.commonNeighbors u v)
        (fun w ↦ by simp)]
    refine Finset.card_bij (fun w _ ↦ w - u) (fun w hw ↦ ?_)
      (fun w₁ _ w₂ _ h ↦ sub_left_inj.mp h) (fun s hs ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_commonNeighbors,
        circulantGraph_adj_iff hS, G] at hw ⊢
      exact ⟨hw.1, by simpa [sub_sub_sub_cancel_right] using hw.2⟩
    · simp only [Finset.mem_filter] at hs
      refine ⟨u + s, ?_, add_sub_cancel_left u s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_commonNeighbors,
        circulantGraph_adj_iff hS, add_sub_cancel_left, G]
      refine ⟨hs.1, ?_⟩
      have heq : u + s - v = s - (v - u) := by ring
      rw [heq]
      exact hs.2
  refine
    { card := ZMod.card p
      regular := fun v ↦ by convert isRegularOfDegree_circulantGraph hS v
      of_adj := fun u v huv ↦ by
        rw [hcommon u v huv.ne, ite_eq_left ((circulantGraph_adj_iff hS u v).mp huv)]
      of_not_adj := fun u v huv hnuv ↦ by
        have hnot : v - u ∉ S := mt (circulantGraph_adj_iff hS u v).mpr hnuv
        rw [hcommon u v huv, ite_eq_right hnot] }

/-- For a prime `p ≡ 1 [MOD 4]`, the nonzero quadratic residues `ZMod.quadResidues p` form a
symmetric loopless connection set. -/
theorem isSymmLoopless_quadResidues {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    IsSymmLoopless p (ZMod.quadResidues p) := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [ZMod.mem_quadResidues]
    exact ZMod.not_isQuadResidue_zero
  · have hm1_sq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hm1 : (-1 : ZMod p).IsQuadResidue := ZMod.isQuadResidue_iff.mpr ⟨isUnit_one.neg, hm1_sq⟩
    rw [ZMod.mem_quadResidues] at hs ⊢
    simpa only [neg_one_mul] using hm1.mul hs

private lemma sum_quadraticChar_mul_sub {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {d : ZMod p}
    (hd : d ≠ 0) :
    (∑ x : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) (x - d)) = -1 := by
  have hp_rc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hzero : quadraticChar (ZMod p) 0 * quadraticChar (ZMod p) (0 - d) = 0 := by
    rw [quadraticChar_zero, zero_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), hzero, zero_add]
  have hterm : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) x * quadraticChar (ZMod p) (x - d) =
        quadraticChar (ZMod p) (1 - d * x⁻¹) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hinv_eq : quadraticChar (ZMod p) x⁻¹ = quadraticChar (ZMod p) x := by
      have hmul : quadraticChar (ZMod p) x * quadraticChar (ZMod p) x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
      have hsq : quadraticChar (ZMod p) x * quadraticChar (ZMod p) x = 1 := by
        rw [← sq, quadraticChar_sq_one hx0]
      exact mul_left_cancel₀ (by rintro h0; simp [h0] at hsq) (hmul.trans hsq.symm)
    rw [← hinv_eq, ← map_mul]
    congr 1
    field_simp [hx0]
  rw [Finset.sum_congr rfl hterm]
  have hbij : (∑ x ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (1 - d * x⁻¹)) =
      ∑ y ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) y := by
    refine Finset.sum_bij (fun x _ ↦ 1 - d * x⁻¹) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    · have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      exact Finset.mem_erase.mpr
        ⟨fun h1 ↦ mul_ne_zero hd (inv_ne_zero hx0) (sub_eq_self.mp h1), Finset.mem_univ _⟩
    · have hdx : d * x₁⁻¹ = d * x₂⁻¹ := sub_right_inj.mp h
      exact inv_injective (mul_left_cancel₀ hd hdx)
    · have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm
      refine ⟨d * (1 - y)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hd (inv_ne_zero hy1),
        Finset.mem_univ _⟩, ?_⟩
      field_simp [hd, hy1]
      ring
  rw [hbij, Finset.sum_erase_eq_sub (Finset.mem_univ (1 : ZMod p)),
    quadraticChar_sum_zero hp_rc, map_one, zero_sub]

/-- For every prime `p` with `p % 4 = 1`, the Paley circulant graph
`Cay(ZMod p, ZMod.quadResidues p)` is strongly regular with parameters
`(p, (p - 1) / 2, (p - 5) / 4, (p - 1) / 4)`. -/
theorem circulantGraph_quadResidues_isSRGWith {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    [DecidableRel (SimpleGraph.circulantGraph (ZMod.quadResidues p : Set (ZMod p))).Adj] :
    (SimpleGraph.circulantGraph (ZMod.quadResidues p : Set (ZMod p))).IsSRGWith
      p ((p - 1) / 2) ((p - 5) / 4) ((p - 1) / 4) := by
  have hp5 : 5 ≤ p := by
    have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hp2 : p ≠ 2 := by omega
  have hp_rc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hS := isSymmLoopless_quadResidues hp4
  have hcard : (ZMod.quadResidues p).card = (p - 1) / 2 := ZMod.card_quadResidues_prime hp2
  rw [← hcard]
  refine circulantGraph_isSRGWith_of_forall hS (ℓ := (p - 5) / 4) (μ := (p - 1) / 4) fun d hd ↦ ?_
  let χ := quadraticChar (ZMod p)
  have hm1_sq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hm1_χ : χ (-1) = 1 := (quadraticChar_one_iff_isSquare (by simp)).mpr hm1_sq
  have hχ_neg : χ (-d) = χ d := by rw [← neg_one_mul, map_mul, hm1_χ, one_mul]
  have hsum0 : (∑ x : ZMod p, χ x) = 0 := quadraticChar_sum_zero hp_rc
  have htot : (∑ x : ZMod p, (1 + χ x) * (1 + χ (x - d))) = (p : ℤ) - 1 := by
    have hexp : ∀ x : ZMod p, (1 + χ x) * (1 + χ (x - d)) =
        1 + χ x + χ (x - d) + χ x * χ (x - d) := fun x ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, hsum0, add_zero]
    have hshift : (∑ x : ZMod p, χ (x - d)) = 0 :=
      (Fintype.sum_equiv (Equiv.subRight d) (fun x ↦ χ (x - d)) (fun x ↦ χ x)
        (fun _ ↦ rfl)).trans hsum0
    rw [hshift, add_zero, sum_quadraticChar_mul_sub hp2 hd]
    ring
  have hsplit : (∑ x : ZMod p, (1 + χ x) * (1 + χ (x - d))) =
      (1 + χ (-d)) + (1 + χ d) +
        ∑ x ∈ (Finset.univ.erase (0 : ZMod p)).erase d, (1 + χ x) * (1 + χ (x - d)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), zero_sub,
      quadraticChar_zero, add_zero, one_mul]
    rw [← Finset.add_sum_erase (Finset.univ.erase 0) _
        (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ d⟩),
      sub_self, quadraticChar_zero, add_zero, mul_one]
    ring
  let cnt : ℕ := ((ZMod.quadResidues p).filter fun s ↦ s - d ∈ ZMod.quadResidues p).card
  have hrest : (∑ x ∈ (Finset.univ.erase (0 : ZMod p)).erase d, (1 + χ x) * (1 + χ (x - d))) =
      4 * (cnt : ℤ) := by
    have hite : ∀ x ∈ (Finset.univ.erase (0 : ZMod p)).erase d,
        (1 + χ x) * (1 + χ (x - d)) =
          if x ∈ (ZMod.quadResidues p).filter (fun s ↦ s - d ∈ ZMod.quadResidues p)
          then 4 else 0 := by
      intro x hx
      have hxd : x ≠ d := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hxd0 : x - d ≠ 0 := sub_ne_zero.mpr hxd
      have hmem : ∀ y : ZMod p, y ≠ 0 → (y ∈ ZMod.quadResidues p ↔ χ y = 1) := fun y hy ↦ by
        rw [ZMod.mem_quadResidues, ZMod.isQuadResidue_iff,
          and_iff_right (isUnit_iff_ne_zero.mpr hy), quadraticChar_one_iff_isSquare hy]
      split_ifs with hmem_f
      · rcases Finset.mem_filter.mp hmem_f with ⟨h1, h2⟩
        rw [(hmem x hx0).mp h1, (hmem (x - d) hxd0).mp h2]
        norm_num
      · rw [Finset.mem_filter, not_and_or] at hmem_f
        rcases hmem_f with h1 | h2
        · have hn1 : χ x = -1 :=
            (quadraticChar_eq_neg_one_iff_not_one hx0).mpr (mt (hmem x hx0).mpr h1)
          rw [hn1]
          ring
        · have hn2 : χ (x - d) = -1 :=
            (quadraticChar_eq_neg_one_iff_not_one hxd0).mpr (mt (hmem (x - d) hxd0).mpr h2)
          rw [hn2]
          ring
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm 4]
    congr 1
    dsimp only [cnt]
    rw [Finset.inter_eq_right.mpr]
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    refine Finset.mem_erase.mpr ⟨fun hxd ↦ ?_,
      Finset.mem_erase.mpr ⟨fun hx0 ↦ ?_, Finset.mem_univ x⟩⟩
    · rw [hxd, sub_self] at hx'
      exact hS.1 hx'.2
    · exact hS.1 (hx0 ▸ hx'.1)
  have heq : 4 * (cnt : ℤ) = (p : ℤ) - 3 - 2 * χ d := by
    linarith
  change cnt = if d ∈ ZMod.quadResidues p then (p - 5) / 4 else (p - 1) / 4
  by_cases hdS : d ∈ ZMod.quadResidues p
  · have hχd : χ d = 1 := by
      rw [ZMod.mem_quadResidues, ZMod.isQuadResidue_iff] at hdS
      exact (quadraticChar_one_iff_isSquare hd).mpr hdS.2
    rw [ite_eq_left hdS]
    rw [hχd] at heq
    omega
  · have hχd : χ d = -1 := by
      rw [ZMod.mem_quadResidues, ZMod.isQuadResidue_iff, not_and] at hdS
      exact quadraticChar_neg_one_iff_not_isSquare.mpr (hdS (isUnit_iff_ne_zero.mpr hd))
    rw [ite_eq_right hdS]
    rw [hχd] at heq
    omega

/-- Nonzero quadratic residues modulo `13`. -/
@[expose]
def paley13Set : Finset (ZMod 13) := {1, 3, 4, 9, 10, 12}

/-- Definitional unfolding of `paley13Set`. -/
theorem paley13Set_def : paley13Set = ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13)) := by
  rfl

/-- `paley13Set` coincides with `ZMod.quadResidues 13`. -/
theorem paley13Set_eq_quadResidues : paley13Set = ZMod.quadResidues 13 := by
  ext x
  rw [ZMod.mem_quadResidues,
    @ZMod.isQuadResidue_iff_pow_sub_one_div_two_eq_one 13 ⟨by decide⟩ (by decide) x]
  revert x
  decide

/-- `paley13Set` is symmetric and loopless in `ZMod 13`. -/
theorem isSymmLoopless_paley13Set : IsSymmLoopless 13 paley13Set := by
  rw [paley13Set_eq_quadResidues]
  exact @isSymmLoopless_quadResidues 13 ⟨by decide⟩ (by decide)

/-- The Paley circulant graph over `ZMod 13` is strongly regular with parameters `(13, 6, 2, 3)`. -/
theorem isSRGWith_paley13
    [DecidableRel (SimpleGraph.circulantGraph (paley13Set : Set (ZMod 13))).Adj] :
    (SimpleGraph.circulantGraph (paley13Set : Set (ZMod 13))).IsSRGWith 13 6 2 3 := by
  have h := @circulantGraph_quadResidues_isSRGWith 13 ⟨by decide⟩ (by decide) _
  simpa only [← paley13Set_eq_quadResidues] using h

/-- Nonzero quadratic residues modulo `17`. -/
@[expose]
def paley17Set : Finset (ZMod 17) := {1, 2, 4, 8, 9, 13, 15, 16}

/-- Definitional unfolding of `paley17Set`. -/
theorem paley17Set_def : paley17Set = ({1, 2, 4, 8, 9, 13, 15, 16} : Finset (ZMod 17)) := by
  rfl

/-- `paley17Set` coincides with `ZMod.quadResidues 17`. -/
theorem paley17Set_eq_quadResidues : paley17Set = ZMod.quadResidues 17 := by
  ext x
  rw [ZMod.mem_quadResidues,
    @ZMod.isQuadResidue_iff_pow_sub_one_div_two_eq_one 17 ⟨by decide⟩ (by decide) x]
  revert x
  decide

/-- `paley17Set` is symmetric and loopless in `ZMod 17`. -/
theorem isSymmLoopless_paley17Set : IsSymmLoopless 17 paley17Set := by
  rw [paley17Set_eq_quadResidues]
  exact @isSymmLoopless_quadResidues 17 ⟨by decide⟩ (by decide)

/-- The Paley circulant graph over `ZMod 17` is strongly regular with parameters `(17, 8, 3, 4)`. -/
theorem isSRGWith_paley17
    [DecidableRel (SimpleGraph.circulantGraph (paley17Set : Set (ZMod 17))).Adj] :
    (SimpleGraph.circulantGraph (paley17Set : Set (ZMod 17))).IsSRGWith 17 8 3 4 := by
  have h := @circulantGraph_quadResidues_isSRGWith 17 ⟨by decide⟩ (by decide) _
  simpa only [← paley17Set_eq_quadResidues] using h

end PaleyAndHelpers

/-! ### 2. Basis Vectors, Grover Coin Spectrum (Remark 2.5), and Key Identities
-/

section KeyIdentities

/-- The uniform unit vector `|v_+⟩ = (1 / √k) ∑_{s ∈ S} |s⟩` in `EuclideanSpace ℂ S`. -/
noncomputable def ketVPlus (p : ℕ) (S : Finset (ZMod p)) : EuclideanSpace ℂ S :=
  WithLp.toLp 2 fun _ : S ↦ ((Real.sqrt S.card : ℝ) : ℂ)⁻¹

/-- Definitional unfolding of `ketVPlus`. -/
theorem ketVPlus_def (p : ℕ) (S : Finset (ZMod p)) :
    ketVPlus p S = WithLp.toLp 2 fun _ : S ↦ ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ := by
  rfl

/-- Coordinate evaluation of `ketVPlus`. -/
@[simp, grind =]
theorem ketVPlus_apply (p : ℕ) (S : Finset (ZMod p)) (s : S) :
    ketVPlus p S s = ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ := by
  rfl

/-- The frequency-`j` Fourier vector `|φ_j⟩ = (1 / √k) ∑_{s ∈ S} ω^{js} |s⟩` in
`EuclideanSpace ℂ S`. -/
noncomputable def ketPhi (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (j : ZMod p) :
    EuclideanSpace ℂ S :=
  WithLp.toLp 2 fun s : S ↦ ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * s.1)

/-- Definitional unfolding of `ketPhi`. -/
theorem ketPhi_def (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (j : ZMod p) :
    ketPhi p S j =
      WithLp.toLp 2 fun s : S ↦ ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * s.1) := by
  rfl

/-- Coordinate evaluation of `ketPhi`. -/
@[simp, grind =]
theorem ketPhi_apply (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (j : ZMod p) (s : S) :
    ketPhi p S j s = ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * s.1) := by
  rfl

/-- For nonempty `S`, `ketVPlus p S` is a unit vector: `⟪ketVPlus p S, ketVPlus p S⟫_ℂ = 1`. -/
theorem inner_ketVPlus_self {p : ℕ} {S : Finset (ZMod p)} (hSne : S.Nonempty) :
    inner ℂ (ketVPlus p S) (ketVPlus p S) = 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ketVPlus_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [starRingEnd_inv_sqrt_nat, inv_sqrt_mul_inv_sqrt]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hSne.card_pos.ne')

/-- For nonempty `S`, `ketPhi p S j` is a unit vector: `⟪ketPhi p S j, ketPhi p S j⟫_ℂ = 1`. -/
theorem inner_ketPhi_self {p : ℕ} [NeZero p] {S : Finset (ZMod p)} (hSne : S.Nonempty)
    (j : ZMod p) :
    inner ℂ (ketPhi p S j) (ketPhi p S j) = 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ketPhi_apply]
  have hsum : (∑ s : S,
      (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * s.1)) *
        starRingEnd ℂ (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * s.1))) =
      ∑ _ : S, (S.card : ℂ)⁻¹ := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [RingHom.map_mul, starRingEnd_inv_sqrt_nat, starRingEnd_stdAddChar]
    calc (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * s.1)) *
          (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(j * s.1)))
        = (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ((Real.sqrt S.card : ℝ) : ℂ)⁻¹) *
            (ZMod.stdAddChar (j * s.1) * ZMod.stdAddChar (-(j * s.1))) := by ring
      _ = (S.card : ℂ)⁻¹ * 1 := by
            rw [inv_sqrt_mul_inv_sqrt, ← AddChar.map_add_eq_mul, add_neg_cancel,
              AddChar.map_zero_eq_one]
      _ = (S.card : ℂ)⁻¹ := mul_one _
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hSne.card_pos.ne')

/-- Inner product between `ketVPlus p S` and `ketPhi p S j`:
`⟪ketVPlus p S, ketPhi p S j⟫_ℂ = circulantAdjEig p S j / S.card`. -/
theorem inner_ketVPlus_ketPhi (p : ℕ) [NeZero p] (S : Finset (ZMod p)) (j : ZMod p) :
    inner ℂ (ketVPlus p S) (ketPhi p S j) = circulantAdjEig p S j / (S.card : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ketVPlus_apply, ketPhi_apply]
  have hsum : (∑ s : S,
      (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * s.1)) *
        starRingEnd ℂ ((Real.sqrt S.card : ℝ) : ℂ)⁻¹) =
      ∑ s : S, (S.card : ℂ)⁻¹ * ZMod.stdAddChar (j * s.1) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [starRingEnd_inv_sqrt_nat]
    calc (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * s.1)) *
          ((Real.sqrt S.card : ℝ) : ℂ)⁻¹
        = (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ((Real.sqrt S.card : ℝ) : ℂ)⁻¹) *
            ZMod.stdAddChar (j * s.1) := by ring
      _ = (S.card : ℂ)⁻¹ * ZMod.stdAddChar (j * s.1) := by rw [inv_sqrt_mul_inv_sqrt]
  rw [hsum, ← Finset.mul_sum, Finset.sum_coe_sort S (fun s ↦ (ZMod.stdAddChar (j * s) : ℂ)),
    ← circulantAdjEig_def, div_eq_mul_inv, mul_comm]

/-- For nonempty `S`, `ketVPlus p S` is a `+1`-eigenvector of `groverCoinMatrix p S`. -/
theorem toEuclideanLin_groverCoinMatrix_ketVPlus {p : ℕ} {S : Finset (ZMod p)}
    (hSne : S.Nonempty) :
    Matrix.toEuclideanLin (groverCoinMatrix p S) (ketVPlus p S) = ketVPlus p S := by
  ext s'
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hsum : (∑ s : S, groverCoinMatrix p S s' s * ketVPlus p S s) =
      ((2 / (S.card : ℂ)) * (S.card : ℂ) - 1) * ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ := by
    have hterm : ∀ s : S, groverCoinMatrix p S s' s * ketVPlus p S s =
        (2 / (S.card : ℂ)) * ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ -
          if s' = s then ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ else 0 := fun s ↦ by
      rw [groverCoinMatrix_apply, ketVPlus_apply, sub_mul]
      split_ifs <;> simp
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
  rw [hsum, ketVPlus_apply]
  field_simp [hcard_ne]
  ring

/-- Every vector orthogonal to `ketVPlus p S` is a `-1`-eigenvector of `groverCoinMatrix p S`. -/
theorem toEuclideanLin_groverCoinMatrix_of_ortho {p : ℕ} (S : Finset (ZMod p))
    {x : EuclideanSpace ℂ S} (hx : inner ℂ (ketVPlus p S) x = 0) :
    Matrix.toEuclideanLin (groverCoinMatrix p S) x = -x := by
  ext s'
  simp only [PiLp.neg_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hx0 : (2 / (S.card : ℂ)) * ∑ s : S, x s = 0 := by
    have hin := congrArg (fun z : ℂ ↦ 2 * (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * z)) hx
    simp only [mul_zero, PiLp.inner_apply, RCLike.inner_apply, ketVPlus_apply,
      starRingEnd_inv_sqrt_nat, ← Finset.sum_mul] at hin
    calc (2 / (S.card : ℂ)) * ∑ s : S, x s
        = 2 * (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ *
            ((∑ s : S, x s) * ((Real.sqrt S.card : ℝ) : ℂ)⁻¹)) := by
          rw [div_eq_mul_inv, ← inv_sqrt_mul_inv_sqrt]
          ring
      _ = 0 := hin
  have hterm : ∀ s : S, groverCoinMatrix p S s' s * x s =
      (2 / (S.card : ℂ)) * x s - if s' = s then x s else 0 := fun s ↦ by
    rw [groverCoinMatrix_apply, sub_mul]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hx0, zero_sub,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- For nonempty `S`, `(groverCoinMatrix p S).charpoly` equals
`(X - 1) * (X + 1) ^ (S.card - 1)` (eigenvalue `+1` with multiplicity `1` and `-1` with
multiplicity `S.card - 1`). -/
theorem charpoly_groverCoinMatrix {p : ℕ} {S : Finset (ZMod p)} (hSne : S.Nonempty) :
    (groverCoinMatrix p S).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 1) ^ (S.card - 1) := by
  classical
  let E := EuclideanSpace ℂ S
  let e₀ : E := ketVPlus p S
  let W : Submodule ℂ E := Submodule.span ℂ ({e₀} : Set E)
  have he₀_norm : inner ℂ e₀ e₀ = 1 := inner_ketVPlus_self hSne
  have hW_dim : Module.finrank ℂ W = 1 :=
    finrank_span_singleton fun h0 ↦ by simp [h0] at he₀_norm
  have hnPerp : Module.finrank ℂ Wᗮ = S.card - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [hW_dim, finrank_euclideanSpace, Fintype.card_coe] at hadd
    omega
  let bPerp : OrthonormalBasis (Fin (Module.finrank ℂ Wᗮ)) ℂ Wᗮ := stdOrthonormalBasis ℂ Wᗮ
  let vAll : Unit ⊕ Fin (Module.finrank ℂ Wᗮ) → E :=
    Sum.elim (fun _ ↦ e₀) (fun m ↦ (bPerp m : E))
  have hvAll_ortho : Orthonormal ℂ vAll := by
    refine ⟨fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
    · rcases i with ⟨⟩ | m
      · simp only [vAll, Sum.elim_inl]
        have h : (‖e₀‖ : ℂ) ^ 2 = ((1 : ℝ) : ℂ) := by
          simpa [inner_self_eq_norm_sq_to_K] using he₀_norm
        have hr : ‖e₀‖ ^ 2 = 1 := by exact_mod_cast h
        nlinarith [norm_nonneg e₀]
      · exact bPerp.orthonormal.norm_eq_one m
    · rcases i₁ with ⟨⟩ | m₁ <;> rcases i₂ with ⟨⟩ | m₂
      · exact absurd rfl hne
      · exact (bPerp m₂).2 e₀ (Submodule.subset_span (Set.mem_singleton e₀))
      · simp only [vAll, Sum.elim_inr, Sum.elim_inl]
        rw [← inner_conj_symm,
          (bPerp m₁).2 e₀ (Submodule.subset_span (Set.mem_singleton e₀)), map_zero]
      · simp only [vAll, Sum.elim_inr, ← Submodule.coe_inner]
        exact bPerp.orthonormal.inner_eq_zero fun h ↦ hne (congrArg Sum.inr h)
  have hcard : Fintype.card (Unit ⊕ Fin (Module.finrank ℂ Wᗮ)) = Module.finrank ℂ E := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, hnPerp, finrank_euclideanSpace,
      Fintype.card_coe]
    have hk : 1 ≤ S.card := hSne.card_pos
    omega
  let B : OrthonormalBasis (Unit ⊕ Fin (Module.finrank ℂ Wᗮ)) ℂ E :=
    OrthonormalBasis.mk hvAll_ortho
      (Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hvAll_ortho.linearIndependent, hcard])).ge
  have hB : ⇑B = vAll := OrthonormalBasis.coe_mk hvAll_ortho _
  have hM : (groverCoinMatrix p S).charpoly =
      (Matrix.toEuclideanLin (groverCoinMatrix p S)).charpoly := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.charpoly_toLin (groverCoinMatrix p S) (EuclideanSpace.basisFun S ℂ).toBasis]
  let μ : Unit ⊕ Fin (Module.finrank ℂ Wᗮ) → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have heig : ∀ i, Matrix.toEuclideanLin (groverCoinMatrix p S) (B i) = μ i • B i := by
    intro i
    rw [hB]
    rcases i with ⟨⟩ | m
    · simp only [vAll, Sum.elim_inl, μ, one_smul]
      exact toEuclideanLin_groverCoinMatrix_ketVPlus hSne
    · simp only [vAll, Sum.elim_inr, μ, neg_one_smul]
      exact toEuclideanLin_groverCoinMatrix_of_ortho S
        ((bPerp m).2 e₀ (Submodule.subset_span (Set.mem_singleton e₀)))
  have hdiag : LinearMap.toMatrix B.toBasis B.toBasis
      (Matrix.toEuclideanLin (groverCoinMatrix p S)) = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, heig j, map_smul,
      ← OrthonormalBasis.coe_toBasis, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [hM, ← LinearMap.charpoly_toMatrix (Matrix.toEuclideanLin (groverCoinMatrix p S)) B.toBasis,
    hdiag, Matrix.charpoly_diagonal, Fintype.prod_sum_type, Fintype.prod_unique]
  simp [μ, hnPerp, sub_neg_eq_add]

/-- Coordinate action of the Fourier shift block `shiftBlock p S j` on `EuclideanSpace ℂ S`
when `S` is closed under negation. -/
theorem toEuclideanLin_shiftBlock_apply {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (j : ZMod p) (x : EuclideanSpace ℂ S) (s : S) :
    Matrix.toEuclideanLin (shiftBlock p S j) x s =
      ZMod.stdAddChar (-(j * s.1)) * x ⟨-s.1, hSymm s.1 s.2⟩ := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  let t₀ : S := ⟨-s.1, hSymm s.1 s.2⟩
  rw [Finset.sum_eq_single t₀
    (fun t _ ht ↦ by
      have hne : s.1 ≠ -t.1 := fun h ↦ ht (Subtype.ext (neg_eq_iff_eq_neg.mpr h).symm)
      rw [shiftBlock_apply, ite_eq_right hne, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [shiftBlock_apply, ite_eq_left (by simp [t₀]), mul_neg]

/-- Coordinate formula for `shiftBlock p S j` applied to `ketPhi p S j`: when `S` is closed
under negation, the `s`-coordinate equals `(√S.card)⁻¹ * ω^{-(2js)}`. -/
theorem toEuclideanLin_shiftBlock_ketPhi_apply {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (j : ZMod p) (s : S) :
    Matrix.toEuclideanLin (shiftBlock p S j) (ketPhi p S j) s =
      ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(2 * j * s.1)) := by
  rw [toEuclideanLin_shiftBlock_apply hSymm, ketPhi_apply]
  calc ZMod.stdAddChar (-(j * s.1)) *
        (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * (-s.1)))
      = ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ *
          (ZMod.stdAddChar (-(j * s.1)) * ZMod.stdAddChar (j * (-s.1))) := by ring
    _ = ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(2 * j * s.1)) := by
          rw [← AddChar.map_add_eq_mul]
          congr 2
          ring

/-- Basis-ket expansion of `shiftBlock p S j` applied to `ketPhi p S j`: when `S` is closed
under negation, `S^(j)|φ_j⟩ = (1 / √S.card) ∑_{s ∈ S} ω^{2js} |-s⟩`. -/
theorem toEuclideanLin_shiftBlock_ketPhi {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (j : ZMod p) :
    Matrix.toEuclideanLin (shiftBlock p S j) (ketPhi p S j) =
      ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ •
        ∑ s : S, ZMod.stdAddChar (2 * j * s.1) •
          EuclideanSpace.single ⟨-s.1, hSymm s.1 s.2⟩ (1 : ℂ) := by
  ext t
  rw [toEuclideanLin_shiftBlock_ketPhi_apply hSymm, PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hsum_eval : ∀ (u : Finset S) (f : S → EuclideanSpace ℂ S),
      (∑ s ∈ u, f s) t = ∑ s ∈ u, f s t := fun u f ↦
    map_sum (AddMonoidHom.mk' (fun v : EuclideanSpace ℂ S ↦ v t) fun _ _ ↦ rfl) f u
  rw [hsum_eval]
  let s₀ : S := ⟨-t.1, hSymm t.1 t.2⟩
  rw [Finset.sum_eq_single s₀
    (fun s _ hs ↦ by
      have hne : t ≠ (⟨-s.1, hSymm s.1 s.2⟩ : S) := fun h ↦
        hs (Subtype.ext (neg_eq_iff_eq_neg.mp (congrArg Subtype.val h.symm)))
      simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_eq_of_ne 2 hne, smul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have heq_t : t = (⟨-s₀.1, hSymm s₀.1 s₀.2⟩ : S) := Subtype.ext (neg_neg t.1).symm
  simp only [PiLp.smul_apply, EuclideanSpace.single, ← heq_t, PiLp.single_eq_same, smul_eq_mul,
    mul_one]
  dsimp only [s₀]
  rw [mul_neg]

/-- When `S` is closed under negation,
`⟪ketVPlus p S, toEuclideanLin (shiftBlock p S j) (ketVPlus p S)⟫_ℂ =`
`circulantAdjEig p S j / S.card`. -/
theorem inner_ketVPlus_shiftBlock_ketVPlus {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (j : ZMod p) :
    inner ℂ (ketVPlus p S) (Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S)) =
      circulantAdjEig p S j / (S.card : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, toEuclideanLin_shiftBlock_apply hSymm,
    ketVPlus_apply]
  have hsum_term : (∑ s : S,
      (ZMod.stdAddChar (-(j * s.1)) * ((Real.sqrt S.card : ℝ) : ℂ)⁻¹) *
        starRingEnd ℂ ((Real.sqrt S.card : ℝ) : ℂ)⁻¹) =
      ∑ s : S, (S.card : ℂ)⁻¹ * ZMod.stdAddChar (-(j * s.1)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [starRingEnd_inv_sqrt_nat]
    calc (ZMod.stdAddChar (-(j * s.1)) * ((Real.sqrt S.card : ℝ) : ℂ)⁻¹) *
          ((Real.sqrt S.card : ℝ) : ℂ)⁻¹
        = (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ((Real.sqrt S.card : ℝ) : ℂ)⁻¹) *
            ZMod.stdAddChar (-(j * s.1)) := by ring
      _ = (S.card : ℂ)⁻¹ * ZMod.stdAddChar (-(j * s.1)) := by rw [inv_sqrt_mul_inv_sqrt]
  rw [hsum_term, ← Finset.mul_sum,
    Finset.sum_coe_sort S (fun s ↦ (ZMod.stdAddChar (-(j * s)) : ℂ))]
  have hsum : (∑ s ∈ S, (ZMod.stdAddChar (-(j * s)) : ℂ)) = circulantAdjEig p S j := by
    rw [circulantAdjEig_def]
    refine Finset.sum_bij (fun s _ ↦ -s) (fun s hs ↦ hSymm s hs)
      (fun s₁ _ s₂ _ h ↦ neg_inj.mp h) (fun s hs ↦ ⟨-s, hSymm s hs, neg_neg s⟩)
      (fun s _ ↦ by rw [mul_neg])
  rw [hsum, div_eq_mul_inv, mul_comm]

/-- When `S` is closed under negation,
`⟪ketPhi p S j, toEuclideanLin (shiftBlock p S j) (ketPhi p S j)⟫_ℂ =`
`circulantAdjEig p S (3 * j) / S.card`. -/
theorem inner_ketPhi_shiftBlock_ketPhi {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hSymm : ∀ s ∈ S, -s ∈ S) (j : ZMod p) :
    inner ℂ (ketPhi p S j) (Matrix.toEuclideanLin (shiftBlock p S j) (ketPhi p S j)) =
      circulantAdjEig p S (3 * j) / (S.card : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, toEuclideanLin_shiftBlock_ketPhi_apply hSymm,
    ketPhi_apply]
  have hsum_term : (∑ s : S,
      (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(2 * j * s.1))) *
        starRingEnd ℂ (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (j * s.1))) =
      ∑ s : S, (S.card : ℂ)⁻¹ * ZMod.stdAddChar (3 * j * (-s.1)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [RingHom.map_mul, starRingEnd_inv_sqrt_nat, starRingEnd_stdAddChar]
    calc (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(2 * j * s.1))) *
          (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(j * s.1)))
        = (((Real.sqrt S.card : ℝ) : ℂ)⁻¹ * ((Real.sqrt S.card : ℝ) : ℂ)⁻¹) *
            (ZMod.stdAddChar (-(2 * j * s.1)) * ZMod.stdAddChar (-(j * s.1))) := by ring
      _ = (S.card : ℂ)⁻¹ * ZMod.stdAddChar (3 * j * (-s.1)) := by
            rw [inv_sqrt_mul_inv_sqrt, ← AddChar.map_add_eq_mul]
            congr 2
            ring
  rw [hsum_term, ← Finset.mul_sum,
    Finset.sum_coe_sort S (fun s ↦ (ZMod.stdAddChar (3 * j * (-s)) : ℂ))]
  have hsum : (∑ s ∈ S, (ZMod.stdAddChar (3 * j * (-s)) : ℂ)) =
      circulantAdjEig p S (3 * j) := by
    rw [circulantAdjEig_def]
    exact Finset.sum_bij (fun s _ ↦ -s) (fun s hs ↦ hSymm s hs)
      (fun s₁ _ s₂ _ h ↦ neg_inj.mp h) (fun s hs ↦ ⟨-s, hSymm s hs, neg_neg s⟩)
      (fun _ _ ↦ rfl)
  rw [hsum, div_eq_mul_inv, mul_comm]

/-- On the Paley strongly regular graph `Cay(ZMod 17, paley17Set)` (`srg(17, 8, 3, 4)`) at
frequency `j = 1`, `⟪ketPhi 17 paley17Set 1, shiftBlock 17 paley17Set 1 (ketPhi 17 paley17Set 1)⟫_ℂ`
is strictly distinct from `circulantAdjEig 17 paley17Set 1 / paley17Set.card`. -/
theorem counterexample_prop_key_paley17 :
    inner ℂ (ketPhi 17 paley17Set 1)
        (Matrix.toEuclideanLin (shiftBlock 17 paley17Set 1) (ketPhi 17 paley17Set 1)) ≠
      circulantAdjEig 17 paley17Set 1 / (paley17Set.card : ℂ) := by
  rw [inner_ketPhi_shiftBlock_ketPhi isSymmLoopless_paley17Set.2 1, mul_one]
  intro heq
  have hcard_nat : paley17Set.card = 8 := by decide
  have hcard : (paley17Set.card : ℂ) = 8 := by rw [hcard_nat]; norm_num
  have ha3 : circulantAdjEig 17 paley17Set 3 = circulantAdjEig 17 paley17Set 1 :=
    (div_left_inj₀ (by rw [hcard]; norm_num)).mp heq
  have hsum_all : (∑ x : ZMod 17, (ZMod.stdAddChar x : ℂ)) = 0 := by
    have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 17 (a := 1) (by decide))
    simpa only [AddChar.mulShift_apply, one_mul] using h
  have hpart : paley17Set ∪ paley17Set.image (fun s ↦ (3 : ZMod 17) * s) =
      Finset.univ.erase (0 : ZMod 17) := by
    decide
  have hdisj : Disjoint paley17Set (paley17Set.image (fun s ↦ (3 : ZMod 17) * s)) := by
    decide
  have hinj : Function.Injective (fun s : ZMod 17 ↦ (3 : ZMod 17) * s) := by
    decide
  have ha_plus : circulantAdjEig 17 paley17Set 1 + circulantAdjEig 17 paley17Set 3 = -1 := by
    have h1 : circulantAdjEig 17 paley17Set 1 =
        ∑ s ∈ paley17Set, (ZMod.stdAddChar s : ℂ) := by
      simp
    have h3 : circulantAdjEig 17 paley17Set 3 =
        ∑ s ∈ paley17Set.image (fun s ↦ (3 : ZMod 17) * s), (ZMod.stdAddChar s : ℂ) := by
      rw [Finset.sum_image (fun s₁ _ s₂ _ h ↦ hinj h), circulantAdjEig_def]
    rw [h1, h3, ← Finset.sum_union hdisj, hpart]
    have h0 : ∑ x ∈ Finset.univ.erase (0 : ZMod 17), (ZMod.stdAddChar x : ℂ) =
        (∑ x : ZMod 17, (ZMod.stdAddChar x : ℂ)) - ZMod.stdAddChar (0 : ZMod 17) :=
      Finset.sum_erase_eq_sub (Finset.mem_univ _)
    rw [h0, hsum_all, AddChar.map_zero_eq_one, zero_sub]
  have hquad := circulantAdjEig_sq_add_smul isSymmLoopless_paley17Set
    isSRGWith_paley17 (by decide : (1 : ZMod 17) ≠ 0)
  have ha_val : circulantAdjEig 17 paley17Set 1 = -1 / 2 := by
    linear_combination (1 / 2 : ℂ) * (ha_plus - ha3)
  rw [ha_val] at hquad
  norm_num at hquad

end KeyIdentities

/-! ### 3. Linear Independence of `|φ_j⟩` and `S^(j)|v_+⟩` -/

section LinearIndependence

/-- For a prime `p`, symmetric loopless `S : Finset (ZMod p)` with `2 ≤ S.card`, and any `j ≠ 0`,
the vectors `ketPhi p S j` and `Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S)` are
linearly independent over `ℂ`. -/
theorem linearIndependent_ketPhi_shiftBlock_ketVPlus {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card)
    {j : ZMod p} (hj : j ≠ 0) :
    LinearIndependent ℂ (fun b : Bool ↦
      if b then ketPhi p S j else Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S)) := by
  have hp2 : 2 < p := three_le_prime_of_isSymmLoopless hS hk
  have hp_odd : Odd p := Nat.Prime.odd_of_ne_two Fact.out (by omega)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsqrt_ne : ((Real.sqrt S.card : ℝ) : ℂ)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hSne.card_pos)).ne'
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at hc
  have hc_eq : c true • ketPhi p S j =
      (-c false) • Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S) := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hc
  by_cases hct : c true = 0
  · rw [hct, zero_smul, neg_smul, zero_eq_neg] at hc_eq
    have hnorm : inner ℂ (Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S))
        (Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S)) = 1 := by
      have hsymm : (Matrix.toEuclideanLin (shiftBlock p S j)).IsSymmetric :=
        (Matrix.isSymmetric_toEuclideanLin_iff (A := shiftBlock p S j)).mpr
          (shiftBlock_conjTranspose hS.2 j)
      have hsq : Matrix.toEuclideanLin (shiftBlock p S j)
          (Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S)) = ketVPlus p S := by
        ext s
        simp only [toEuclideanLin_shiftBlock_apply hS.2, ketVPlus_apply]
        rw [mul_neg, neg_neg, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel,
          AddChar.map_zero_eq_one, one_mul]
      rw [hsymm (ketVPlus p S) _, hsq, inner_ketVPlus_self hSne]
    have hcf : c false = 0 := by
      have hi := congrArg (fun x : EuclideanSpace ℂ S ↦
        inner ℂ (Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S)) x) hc_eq
      rw [inner_smul_right, hnorm, mul_one, inner_zero_right] at hi
      exact hi
    cases b <;> [exact hcf; exact hct]
  · exfalso
    let α : ℂ := (-c false) / c true
    have hα : ketPhi p S j = α • Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S) := by
      calc ketPhi p S j = (c true)⁻¹ • (c true • ketPhi p S j) := by
            rw [smul_smul, inv_mul_cancel₀ hct, one_smul]
        _ = (c true)⁻¹ • ((-c false) • Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S)) :=
              by rw [hc_eq]
        _ = α • Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S) := by
              rw [smul_smul, ← div_eq_inv_mul]
    obtain ⟨s, hs⟩ := hSne
    have hs_coord : ∀ t ∈ S, (ZMod.stdAddChar (2 * j * t) : ℂ) = α := by
      intro t ht
      have hcomp := congrArg (fun x : EuclideanSpace ℂ S ↦ x ⟨t, ht⟩) hα
      simp only [ketPhi_apply, toEuclideanLin_shiftBlock_apply hS.2, ketVPlus_apply,
        PiLp.smul_apply, smul_eq_mul] at hcomp
      have hmul : (ZMod.stdAddChar (j * t) : ℂ) = α * ZMod.stdAddChar (-(j * t)) :=
        mul_left_cancel₀ hsqrt_ne (by linear_combination hcomp)
      calc (ZMod.stdAddChar (2 * j * t) : ℂ)
          = ZMod.stdAddChar (j * t + j * t) := by congr 1; ring
        _ = ZMod.stdAddChar (j * t) * ZMod.stdAddChar (j * t) := AddChar.map_add_eq_mul _ _ _
        _ = (α * ZMod.stdAddChar (-(j * t))) * ZMod.stdAddChar (j * t) := by rw [hmul]
        _ = α * (ZMod.stdAddChar (-(j * t)) * ZMod.stdAddChar (j * t)) := by ring
        _ = α := by
              rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, mul_one]
    have hα2 : α ^ 2 = 1 := by
      calc α ^ 2 = α * α := sq α
        _ = ZMod.stdAddChar (2 * j * s) * ZMod.stdAddChar (-(2 * j * s)) := by
              rw [hs_coord s hs, ← mul_neg, hs_coord (-s) (hS.2 s hs)]
        _ = 1 := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hne0 : (2 * j * s : ZMod p) ≠ 0 := by
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h2
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
        rcases (Nat.dvd_prime Fact.out).mp hdvd with h | h <;> omega
      exact mul_ne_zero (mul_ne_zero h2ne hj) (fun h0 ↦ hS.1 (h0 ▸ hs))
    rcases sq_eq_one_iff.mp hα2 with h1 | hm1
    · exact stdAddChar_ne_one_of_ne_zero hne0 ((hs_coord s hs).trans h1)
    · have hpow := stdAddChar_pow_eq_one (2 * j * s)
      rw [hs_coord s hs, hm1, hp_odd.neg_one_pow] at hpow
      norm_num at hpow

/-- For a prime `p`, symmetric loopless `S : Finset (ZMod p)` with `2 ≤ S.card`, and any `j ≠ 0`,
the span of `ketPhi p S j` and `Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S)` has
complex dimension `2`. -/
theorem finrank_span_ketPhi_shiftBlock_ketVPlus_eq_two {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : IsSymmLoopless p S) (hk : 2 ≤ S.card)
    {j : ZMod p} (hj : j ≠ 0) :
    Module.finrank ℂ (Submodule.span ℂ
      ({ketPhi p S j, Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S)} :
        Set (EuclideanSpace ℂ S))) = 2 := by
  have hli := linearIndependent_ketPhi_shiftBlock_ketVPlus hS hk hj
  have hrange :
      Set.range (fun b : Bool ↦
        if b then ketPhi p S j else Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S)) =
        {ketPhi p S j, Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S)} := by
    ext x
    simp only [Set.mem_range, Bool.exists_bool, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_bool]

/-- For a strongly regular circulant graph `Cay(ZMod p, S)` with `p` prime and degree `k ≥ 2`,
the span of `ketPhi p S j` and `Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S)` has
complex dimension `2` for every `j ≠ 0`. -/
theorem finrank_span_ketPhi_shiftBlock_ketVPlus_eq_two_of_isSRGWith {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : IsSymmLoopless p S) {k ℓ μ : ℕ}
    [DecidableRel (SimpleGraph.circulantGraph (S : Set (ZMod p))).Adj]
    (hSRG : (SimpleGraph.circulantGraph (S : Set (ZMod p))).IsSRGWith p k ℓ μ)
    (hk : 2 ≤ k) {j : ZMod p} (hj : j ≠ 0) :
    Module.finrank ℂ (Submodule.span ℂ
      ({ketPhi p S j, Matrix.toEuclideanLin (shiftBlock p S j) (ketVPlus p S)} :
        Set (EuclideanSpace ℂ S))) = 2 := by
  have hcard : S.card = k := by
    have h1 := isRegularOfDegree_circulantGraph hS 0
    have h2 := hSRG.regular 0
    exact h1.symm.trans (by convert h2)
  exact finrank_span_ketPhi_shiftBlock_ketVPlus_eq_two hS (hcard ▸ hk) hj

end LinearIndependence

end Papers.arxiv_2604_01507
