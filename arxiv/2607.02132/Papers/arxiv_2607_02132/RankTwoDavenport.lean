module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.GroupTheory.FiniteAbelian.Olson

import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Exact Davenport Constant of Finite Abelian Groups of Rank at Most Two

This module proves the van Emde Boas--Olson rank-two Davenport formula in Lean under standard
Lean axioms and formalizes the preparatory Davenport-constant lemmas of Guoqing Wang, *The
universal zero-sum invariant and weighted zero-sum for infinite abelian groups II*
(arXiv:2607.02132v1, Section 3).

First, Chevalley--Warning over $\mathbb{Z}/p\mathbb{Z}$ combined with Olson's prime-square bound
$D(\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}) = 2p - 1$ yields the short zero-sum
theorem $\eta(\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}) \le 3p - 2$: every sequence of
length $3p - 2$ in $\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$ admits a nonempty
zero-sum subsequence of length at most $p$. Strong induction along prime factors of $n_1$ then
establishes $D(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}) = n_1 + n_2 - 1$ whenever
$n_1 \mid n_2$, implying $D(G) = D^*(G)$ for every finite abelian group of rank at most $2$ and
combining with Olson's $p$-group theorem to cover both equality regimes of invariant-factor chains.

## Main declarations

* `exists_nonempty_finset_card_le_sum_eq_zero_zmod_prime_prod`: short zero-sum bound
  $\eta(\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}) \le 3p - 2$ for prime $p$.
* `davenportConstant_zmod_prod_of_dvd`: exact formula
  $D(\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}) = n_1 + n_2 - 1$ for positive
  integers $n_1 \mid n_2$.
* `davenportConstant_pi_zmod_of_le_two`: exact Davenport constant of finite cyclic
  products $\prod_{i < r} \mathbb{Z}/n_i\mathbb{Z}$ with $r \le 2$ and $n_i \mid n_j$ for
  $i \le j$.
* `davenportConstant_eq_invariantFactorDavenportBound_of_rank_le_two`: equality
  $D(G) = D^*(G)$ for finite additive abelian groups with at most two invariant factors.
* `davenportConstant_chain_le_and_eq`: invariant-factor lower bound
  $1 + \sum_{i=1}^r (n_i - 1) \le D(G)$ together with equality when $r \le 2$ or $G$ is a
  $p$-group.
* `davenportConstant_zmod_six_prod_zmod_twelve`: concrete non-prime-power evaluation
  $D(\mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}/12\mathbb{Z}) = 17$.

## Source correspondence

`UniversalZeroSumInvariantII.tex` (arXiv:2607.02132v1, Section 3):
* Lemma 3.1 —
  `exists_nonempty_finset_card_le_sum_eq_zero_zmod_prime_prod`,
  `davenportConstant_zmod_prod_of_dvd`,
  `davenportConstant_pi_zmod_of_le_two`,
  `davenportConstant_eq_invariantFactorDavenportBound_of_rank_le_two`,
  `davenportConstant_chain_le_and_eq`,
  `davenportConstant_zmod_six_prod_zmod_twelve` (combining the rank-two formula with
  `IsAddPGroup.davenportConstant_eq_invariantFactorDavenportBound` from
  `PaperLib.GroupTheory.FiniteAbelian.Olson`).
* Lemma 3.2 —
  `AddCommGroup.add_davenportConstant_sub_one_le`
  (`PaperLib.GroupTheory.FiniteAbelian.Davenport`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup

/-! ### 1. Short zero-sum bound in $\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$ -/

private noncomputable def linPowPoly {σ K : Type*} [Fintype σ] [CommSemiring K]
    (c : σ → K) (d : ℕ) : MvPolynomial σ K :=
  ∑ i : σ, MvPolynomial.C (c i) * MvPolynomial.X i ^ d

private lemma totalDegree_linPowPoly_le {σ K : Type*} [Fintype σ] [CommSemiring K]
    (c : σ → K) (d : ℕ) : (linPowPoly c d).totalDegree ≤ d :=
  MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ by
    rw [MvPolynomial.C_mul_X_pow_eq_monomial]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

private lemma eval_linPowPoly_sub_one {σ : Type*} [Fintype σ] {p : ℕ} [Fact p.Prime]
    (c : σ → ZMod p) (x : σ → ZMod p) :
    MvPolynomial.eval x (linPowPoly c (p - 1)) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ x i ≠ 0), c i := by
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  rw [linPowPoly, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
  by_cases hx : x i = 0
  · simp [hx, zero_pow hp1]
  · simp [hx, ZMod.pow_card_sub_one_eq_one hx]

private noncomputable def cwSystem {p : ℕ} (v : Fin (3 * p - 2) → ZMod p × ZMod p) :
    Fin 3 → MvPolynomial (Fin (3 * p - 2)) (ZMod p)
  | 0 => linPowPoly (fun i ↦ (v i).1) (p - 1)
  | 1 => linPowPoly (fun i ↦ (v i).2) (p - 1)
  | 2 => linPowPoly (fun _ ↦ 1) (p - 1)

private lemma exists_nonzero_cw_solution {p : ℕ} [Fact p.Prime]
    (v : Fin (3 * p - 2) → ZMod p × ZMod p) :
    ∃ x : Fin (3 * p - 2) → ZMod p,
      x ≠ 0 ∧ ∀ k : Fin 3, MvPolynomial.eval x (cwSystem v k) = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hdeg_lt : (∑ k : Fin 3, (cwSystem v k).totalDegree) < Fintype.card (Fin (3 * p - 2)) := by
    have h0 : (cwSystem v 0).totalDegree ≤ p - 1 := totalDegree_linPowPoly_le _ _
    have h1 : (cwSystem v 1).totalDegree ≤ p - 1 := totalDegree_linPowPoly_le _ _
    have h2 : (cwSystem v 2).totalDegree ≤ p - 1 := totalDegree_linPowPoly_le _ _
    rw [Fin.sum_univ_three, Fintype.card_fin]
    omega
  have hz₀ : ∀ k : Fin 3, MvPolynomial.eval (0 : Fin (3 * p - 2) → ZMod p) (cwSystem v k) = 0 := by
    have hev0 (c : Fin (3 * p - 2) → ZMod p) :
        MvPolynomial.eval (0 : Fin (3 * p - 2) → ZMod p) (linPowPoly c (p - 1)) = 0 := by
      rw [eval_linPowPoly_sub_one]
      simp
    intro k
    match k with
    | 0 => exact hev0 _
    | 1 => exact hev0 _
    | 2 => exact hev0 _
  let z₀ : {x : Fin (3 * p - 2) → ZMod p // ∀ k : Fin 3, MvPolynomial.eval x (cwSystem v k) = 0} :=
    ⟨0, hz₀⟩
  have hdvd_sol : p ∣ Fintype.card
      {x : Fin (3 * p - 2) → ZMod p // ∀ k : Fin 3, MvPolynomial.eval x (cwSystem v k) = 0} := by
    convert char_dvd_card_solutions_of_fintype_sum_lt p hdeg_lt
  have hsol_pos := Fintype.card_pos_iff.mpr ⟨z₀⟩
  have hsol_gt : 1 < Fintype.card
      {x : Fin (3 * p - 2) → ZMod p // ∀ k : Fin 3, MvPolynomial.eval x (cwSystem v k) = 0} :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hsol_pos hdvd_sol)
  obtain ⟨z, hz_ne⟩ := Fintype.exists_ne_of_one_lt_card hsol_gt z₀
  exact ⟨z.1, fun h ↦ hz_ne (Subtype.ext h), z.2⟩

private lemma davenportConstant_zmod_prime_prod {p : ℕ} (hp : p.Prime) :
    davenportConstant (ZMod p × ZMod p) = 2 * p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  let eqv : ZMod p × ZMod p ≃+ ZMod (p ^ 1) × ZMod (p ^ 1) :=
    (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv.prodCongr
      (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv
  rw [davenportConstant_congr eqv, davenportConstant_zmod_prime_pow_prod hp 1 1, pow_one]
  have := hp.two_le
  omega

/-- For every prime $p$ and sequence
$v : \mathrm{Fin}\,(3p - 2) \to \mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$, there
exists a nonempty subset $I \subseteq \mathrm{Fin}\,(3p - 2)$ of cardinality $|I| \le p$ whose sum
is zero. -/
theorem exists_nonempty_finset_card_le_sum_eq_zero_zmod_prime_prod
    {p : ℕ} [Fact p.Prime] (v : Fin (3 * p - 2) → ZMod p × ZMod p) :
    ∃ I : Finset (Fin (3 * p - 2)), I.Nonempty ∧ I.card ≤ p ∧ ∑ i ∈ I, v i = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨x, hx_ne, hx_sol⟩ := exists_nonzero_cw_solution v
  let I : Finset (Fin (3 * p - 2)) := Finset.univ.filter fun i ↦ x i ≠ 0
  have hIne : I.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx_ne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hsumI : ∑ i ∈ I, v i = 0 := by
    have h0 := hx_sol 0
    rw [cwSystem, eval_linPowPoly_sub_one] at h0
    have h1 := hx_sol 1
    rw [cwSystem, eval_linPowPoly_sub_one] at h1
    exact Prod.ext (by rw [Prod.fst_sum]; exact h0) (by rw [Prod.snd_sum]; exact h1)
  have hdvdI : p ∣ I.card := by
    have h2 := hx_sol 2
    rw [cwSystem, eval_linPowPoly_sub_one] at h2
    have hcard0 : (I.card : ZMod p) = 0 := by simpa [I] using h2
    exact (ZMod.natCast_eq_zero_iff I.card p).mp hcard0
  have hI_pos : 0 < I.card := Finset.card_pos.mpr hIne
  have hI_le : I.card + 2 ≤ 3 * p := by
    have := (Finset.card_le_univ I).trans_eq (Fintype.card_fin (3 * p - 2))
    omega
  obtain ⟨q, hq⟩ := hdvdI
  have hq_pos : 1 ≤ q := by nlinarith
  have hq_lt : q < 3 := by nlinarith
  have hq_cases : q = 1 ∨ q = 2 := by omega
  rcases hq_cases with rfl | rfl
  · exact ⟨I, hIne, by omega, hsumI⟩
  · have hIcard : I.card = 2 * p := by omega
    obtain ⟨i₀, hi₀⟩ := hIne
    let I' : Finset (Fin (3 * p - 2)) := I.erase i₀
    have hI'card : I'.card = 2 * p - 1 := by
      rw [Finset.card_erase_of_mem hi₀, hIcard]
    have hdav_le : davenportConstant (ZMod p × ZMod p) ≤ I'.card := by
      rw [davenportConstant_zmod_prime_prod hp, hI'card]
    let emb : Fin I'.card ↪ Fin (3 * p - 2) :=
      I'.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    obtain ⟨S, hSne, hSsum⟩ := AddCommMonoid.not_isZeroSumFree_iff.mp <|
      not_isZeroSumFree_of_davenportConstant_le hdav_le (fun t ↦ v (emb t))
    let J : Finset (Fin (3 * p - 2)) := S.map emb
    have hJne : J.Nonempty := Finset.map_nonempty.mpr hSne
    have hJsum : ∑ i ∈ J, v i = 0 := by simpa [J, Finset.sum_map] using hSsum
    have hJI' : J ⊆ I' := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨t, _, rfl⟩
      exact (I'.equivFin.symm t).2
    have hJI : J ⊆ I := hJI'.trans (Finset.erase_subset i₀ I)
    have hJle_I' : J.card ≤ 2 * p - 1 := hI'card ▸ Finset.card_le_card hJI'
    rcases le_or_gt J.card p with hJle | hJgt
    · exact ⟨J, hJne, hJle, hJsum⟩
    · have hsdiff_card : (I \ J).card = I.card - J.card := Finset.card_sdiff_of_subset hJI
      have hsdiff_pos : 0 < (I \ J).card := by omega
      have hsdiff_le : (I \ J).card ≤ p := by omega
      have hsdiff_sum : ∑ i ∈ I \ J, v i = 0 := by
        have hsplit := Finset.sum_sdiff hJI (f := v)
        rw [hJsum, add_zero, hsumI] at hsplit
        exact hsplit
      exact ⟨I \ J, Finset.card_pos.mp hsdiff_pos, hsdiff_le, hsdiff_sum⟩

/-! ### 2. Exact Davenport formula for $\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}$ -/

private def zmodMulProj (p m : ℕ) : ZMod (p * m) →+ ZMod p :=
  (ZMod.castHom (dvd_mul_right p m) (ZMod p)).toAddMonoidHom

private def zmodMulInj (p m : ℕ) [NeZero m] : ZMod m →+ ZMod (p * m) where
  toFun a := ((p * a.val : ℕ) : ZMod (p * m))
  map_zero' := by simp
  map_add' a b := by
    have hmod : m * ((a.val + b.val) / m) + (a + b).val = a.val + b.val := by
      rw [ZMod.val_add]
      exact Nat.div_add_mod (a.val + b.val) m
    have hmul : (p * m) * ((a.val + b.val) / m) + p * (a + b).val = p * a.val + p * b.val := by
      linear_combination p * hmod
    have hcast := congrArg (Nat.cast (R := ZMod (p * m))) hmul
    simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hcast

private lemma zmodMulProj_eq_zero_iff {p m : ℕ} [NeZero p] [NeZero m] (x : ZMod (p * m)) :
    zmodMulProj p m x = 0 ↔ ∃ a : ZMod m, zmodMulInj p m a = x := by
  have hp_pos : 0 < p := NeZero.pos p
  have : NeZero (p * m) := ⟨Nat.mul_ne_zero hp_pos.ne' (NeZero.ne m)⟩
  have hproj_val : zmodMulProj p m x = (x.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    simp [zmodMulProj]
  refine ⟨fun hx0 ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · rw [hproj_val] at hx0
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hx0
    have hlt : q < m := by
      have hval_lt : x.val < p * m := ZMod.val_lt x
      nlinarith
    refine ⟨(q : ZMod m), ?_⟩
    have hq_val : ((q : ZMod m)).val = q := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    simp only [zmodMulInj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hq_val, ← hq,
      ZMod.natCast_zmod_val]
  · subst ha
    simp [zmodMulProj, zmodMulInj]

private lemma pairwise_disjoint_finCases {α : Type*} {j : ℕ} {B₀ : Finset α}
    {B : Fin j → Finset α} (h₀ : ∀ r : Fin j, Disjoint B₀ (B r))
    (hB : Pairwise fun r₁ r₂ ↦ Disjoint (B r₁) (B r₂)) :
    Pairwise fun r₁ r₂ : Fin (j + 1) ↦
      Disjoint (Fin.cases (motive := fun _ ↦ Finset α) B₀ B r₁)
        (Fin.cases (motive := fun _ ↦ Finset α) B₀ B r₂) := by
  intro r₁ r₂
  induction r₁ using Fin.cases with
  | zero =>
    induction r₂ using Fin.cases with
    | zero => intro hne; exact (hne rfl).elim
    | succ s₂ => intro _; simpa using h₀ s₂
  | succ s₁ =>
    induction r₂ using Fin.cases with
    | zero => intro _; simpa using (h₀ s₁).symm
    | succ s₂ => intro hne; simpa using hB fun hs ↦ hne (congrArg Fin.succ hs)

private lemma davenportConstant_zmod_mul_prod_le {p m₁ m₂ : ℕ} [Fact p.Prime]
    [NeZero m₁] [NeZero m₂]
    (ih : davenportConstant (ZMod m₁ × ZMod m₂) ≤ m₁ + m₂ - 1) :
    davenportConstant (ZMod (p * m₁) × ZMod (p * m₂)) ≤ p * m₁ + p * m₂ - 1 := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hm₁ : 1 ≤ m₁ := NeZero.pos m₁
  have hm₂ : 1 ≤ m₂ := NeZero.pos m₂
  let L := p * m₁ + p * m₂ - 1
  have hL_pos : 0 < L := by
    have : 2 ≤ p * m₁ := Nat.mul_le_mul hp2 hm₁
    omega
  rw [davenportConstant_le_iff hL_pos]
  intro v hv
  let π : ZMod (p * m₁) × ZMod (p * m₂) →+ ZMod p × ZMod p :=
    AddMonoidHom.prodMap (zmodMulProj p m₁) (zmodMulProj p m₂)
  let ι : ZMod m₁ × ZMod m₂ →+ ZMod (p * m₁) × ZMod (p * m₂) :=
    AddMonoidHom.prodMap (zmodMulInj p m₁) (zmodMulInj p m₂)
  have hker (x : ZMod (p * m₁) × ZMod (p * m₂)) :
      π x = 0 ↔ ∃ y : ZMod m₁ × ZMod m₂, ι y = x := by
    rcases x with ⟨x₁, x₂⟩
    have hπ : π (x₁, x₂) = (zmodMulProj p m₁ x₁, zmodMulProj p m₂ x₂) := rfl
    have hι (y : ZMod m₁ × ZMod m₂) : ι y = (zmodMulInj p m₁ y.1, zmodMulInj p m₂ y.2) := rfl
    simp only [hπ, hι, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.exists,
      zmodMulProj_eq_zero_iff]
    exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ha, hb⟩,
      fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩
  have hstep : ∀ j ≤ m₁ + m₂ - 2,
      ∃ B : Fin j → Finset (Fin L),
        Pairwise (fun r₁ r₂ ↦ Disjoint (B r₁) (B r₂)) ∧
          ∀ r : Fin j, (B r).Nonempty ∧ (B r).card ≤ p ∧ ∑ i ∈ B r, π (v i) = 0 := by
    intro j hj
    induction j with
    | zero => exact ⟨Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩
    | succ j ihj =>
      obtain ⟨B, hB_disj, hB_prop⟩ := ihj (Nat.le_of_succ_le hj)
      let U : Finset (Fin L) := Finset.univ.biUnion B
      have hU_le : U.card ≤ j * p :=
        Finset.card_biUnion_le.trans <|
          (Finset.sum_le_sum fun r _ ↦ (hB_prop r).2.1).trans (by simp)
      have hUc_card : 3 * p - 2 ≤ Uᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        dsimp only [L]
        have hj3 : j + 3 ≤ m₁ + m₂ := by omega
        have hmul_le : j * p + 3 * p ≤ p * m₁ + p * m₂ := by nlinarith
        omega
      let emb : Fin (3 * p - 2) ↪ Fin L :=
        (Fin.castLEEmb hUc_card).trans
          (Uᶜ.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
      obtain ⟨I₀, hI₀_ne, hI₀_le, hI₀_sum⟩ :=
        exists_nonempty_finset_card_le_sum_eq_zero_zmod_prime_prod fun t ↦ π (v (emb t))
      let B_new : Finset (Fin L) := I₀.map emb
      have hBnew_sub : B_new ⊆ Uᶜ := by
        intro i hi
        rcases Finset.mem_map.mp hi with ⟨t, _, rfl⟩
        exact (Uᶜ.equivFin.symm (Fin.castLE hUc_card t)).2
      have hdisj_new : ∀ r : Fin j, Disjoint B_new (B r) := fun r ↦
        Finset.disjoint_left.mpr fun i hi_new hi_r ↦
          (Finset.mem_compl.mp (hBnew_sub hi_new))
            (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hi_r⟩)
      refine ⟨Fin.cases B_new B, pairwise_disjoint_finCases hdisj_new hB_disj, ?_⟩
      refine Fin.cases ?_ (fun r ↦ hB_prop r)
      exact ⟨Finset.map_nonempty.mpr hI₀_ne, (Finset.card_map emb).trans_le hI₀_le,
        by simpa [B_new, Finset.sum_map] using hI₀_sum⟩
  obtain ⟨B₀, hB₀_disj, hB₀_prop⟩ := hstep (m₁ + m₂ - 2) le_rfl
  let U₀ : Finset (Fin L) := Finset.univ.biUnion B₀
  have hU₀_le : U₀.card ≤ (m₁ + m₂ - 2) * p :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun r _ ↦ (hB₀_prop r).2.1).trans (by simp)
  have hdav_last : davenportConstant (ZMod p × ZMod p) ≤ U₀ᶜ.card := by
    rw [davenportConstant_zmod_prime_prod hp, Finset.card_compl, Fintype.card_fin]
    dsimp only [L]
    have hmul_eq : (m₁ + m₂ - 2) * p + 2 * p = p * m₁ + p * m₂ := by
      have hm_sum : m₁ + m₂ - 2 + 2 = m₁ + m₂ := by omega
      nlinarith
    omega
  let emb_last : Fin U₀ᶜ.card ↪ Fin L :=
    U₀ᶜ.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨I_last, hIlast_ne, hIlast_sum⟩ := AddCommMonoid.not_isZeroSumFree_iff.mp <|
    not_isZeroSumFree_of_davenportConstant_le hdav_last fun t ↦ π (v (emb_last t))
  let B_last : Finset (Fin L) := I_last.map emb_last
  have hBlast_sub : B_last ⊆ U₀ᶜ := by
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨t, _, rfl⟩
    exact (U₀ᶜ.equivFin.symm t).2
  have hdisj_last : ∀ r : Fin (m₁ + m₂ - 2), Disjoint B_last (B₀ r) := fun r ↦
    Finset.disjoint_left.mpr fun i hi_last hi_r ↦
      (Finset.mem_compl.mp (hBlast_sub hi_last))
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hi_r⟩)
  let M := m₁ + m₂ - 2 + 1
  let B : Fin M → Finset (Fin L) := Fin.cases B_last B₀
  have hB_disj : Pairwise (fun r₁ r₂ ↦ Disjoint (B r₁) (B r₂)) :=
    pairwise_disjoint_finCases hdisj_last hB₀_disj
  have hB_ne : ∀ r : Fin M, (B r).Nonempty :=
    Fin.cases (Finset.map_nonempty.mpr hIlast_ne) fun r ↦ (hB₀_prop r).1
  have hB_lift : ∀ r : Fin M, ∃ y : ZMod m₁ × ZMod m₂, ι y = ∑ i ∈ B r, v i := by
    intro r
    rw [← hker, map_sum]
    refine Fin.cases ?_ (fun s ↦ (hB₀_prop s).2.2) r
    simpa [B, B_last, Finset.sum_map] using hIlast_sum
  choose w hw using hB_lift
  have hdav_m : davenportConstant (ZMod m₁ × ZMod m₂) ≤ M := ih.trans_eq (by omega)
  obtain ⟨T, ⟨r₀, hr₀⟩, hT_sum⟩ := AddCommMonoid.not_isZeroSumFree_iff.mp <|
    not_isZeroSumFree_of_davenportConstant_le hdav_m w
  obtain ⟨x₀, hx₀⟩ := hB_ne r₀
  have hSne : (T.biUnion B).Nonempty := ⟨x₀, Finset.mem_biUnion.mpr ⟨r₀, hr₀, hx₀⟩⟩
  have hT_disj : (T : Set (Fin M)).PairwiseDisjoint B := fun _ _ _ _ hne ↦ hB_disj hne
  have hSsum : ∑ i ∈ T.biUnion B, v i = 0 := by
    rw [Finset.sum_biUnion hT_disj, Finset.sum_congr rfl fun r _ ↦ (hw r).symm,
      ← map_sum, hT_sum, map_zero]
  exact AddCommMonoid.isZeroSumFree_iff.mp hv (T.biUnion B) hSne hSsum

/-- **Rank-two Davenport formula**: for positive integers $n_1, n_2$ with $n_1 \mid n_2$,
Davenport's constant of $\mathbb{Z}/n_1\mathbb{Z} \times \mathbb{Z}/n_2\mathbb{Z}$ equals
$n_1 + n_2 - 1$. -/
theorem davenportConstant_zmod_prod_of_dvd {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hdvd : n₁ ∣ n₂) :
    davenportConstant (ZMod n₁ × ZMod n₂) = n₁ + n₂ - 1 := by
  refine le_antisymm ?_ ?_
  · suffices ∀ (k₁ k₂ : ℕ) [NeZero k₁] [NeZero k₂], k₁ ∣ k₂ →
        davenportConstant (ZMod k₁ × ZMod k₂) ≤ k₁ + k₂ - 1 from
      this n₁ n₂ hdvd
    intro k₁
    induction k₁ using Nat.strong_induction_on with
    | ind k₁ ih =>
      intro k₂ _ _ hk_dvd
      have hk₁_pos : 0 < k₁ := NeZero.pos k₁
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk₁_pos) with rfl | hk₁_gt
      · rw [davenportConstant_congr AddEquiv.uniqueProd, davenportConstant_zmod]
        omega
      · let p := k₁.minFac
        have hp : p.Prime := Nat.minFac_prime hk₁_gt.ne'
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨m₁, hm₁⟩ := Nat.minFac_dvd k₁
        obtain ⟨m₂, hm₂⟩ := dvd_trans (Nat.minFac_dvd k₁) hk_dvd
        have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [hm₁, h0, mul_zero] at hk₁_pos
          exact lt_irrefl 0 hk₁_pos
        have hm₂_pos : 0 < m₂ := Nat.pos_of_ne_zero fun h0 ↦ (NeZero.ne k₂) (by
          rw [hm₂, h0, mul_zero])
        have : NeZero m₁ := ⟨hm₁_pos.ne'⟩
        have : NeZero m₂ := ⟨hm₂_pos.ne'⟩
        have hm₁_lt : m₁ < k₁ := by nlinarith [hp.two_le]
        have hm_dvd : m₁ ∣ m₂ := Nat.dvd_of_mul_dvd_mul_left hp.pos (hm₁ ▸ hm₂ ▸ hk_dvd)
        let eqv : ZMod k₁ × ZMod k₂ ≃+ ZMod (p * m₁) × ZMod (p * m₂) :=
          (ZMod.ringEquivCongr hm₁).toAddEquiv.prodCongr (ZMod.ringEquivCongr hm₂).toAddEquiv
        rw [davenportConstant_congr eqv, hm₁, hm₂]
        exact davenportConstant_zmod_mul_prod_le (ih m₁ hm₁_lt m₂ hm_dvd)
  · simpa [davenportConstant_zmod] using
      add_davenportConstant_sub_one_le_prod (ZMod n₁) (ZMod n₂)

/-! ### 3. Invariant-factor chains and finite abelian groups of rank at most two -/

private lemma list_sum_map_sub_one_eq_fin_sum : ∀ (l : List ℕ),
    (l.map (fun d ↦ d - 1)).sum = ∑ i : Fin l.length, (l[i] - 1)
  | [] => by simp
  | a :: rest => by
    rw [List.map_cons, List.sum_cons, list_sum_map_sub_one_eq_fin_sum rest]
    exact (Fin.sum_univ_succ fun i : Fin (rest.length + 1) ↦ (a :: rest)[i] - 1).symm

private lemma ringEquivCongr_trans_self {a b : ℕ} (h1 : a = b) (h2 : b = a) (x : ZMod a) :
    ZMod.ringEquivCongr h2 (ZMod.ringEquivCongr h1 x) = x := by
  subst h1
  simp

/-- For $r \le 2$ and positive integers $(n_i)_{i < r}$ satisfying $n_i \mid n_j$ whenever
$i \le j$, Davenport's constant of $\prod_{i < r} \mathbb{Z}/n_i\mathbb{Z}$ equals
$1 + \sum_{i < r} (n_i - 1)$. -/
theorem davenportConstant_pi_zmod_of_le_two {r : ℕ} (hr : r ≤ 2) (n : Fin r → ℕ)
    [∀ i, NeZero (n i)] (hdvd : ∀ i j : Fin r, i ≤ j → n i ∣ n j) :
    davenportConstant (∀ i : Fin r, ZMod (n i)) = 1 + ∑ i : Fin r, (n i - 1) := by
  rcases r with _ | _ | _ | r
  · simp [davenportConstant_eq_one_iff.mpr (inferInstance : Subsingleton _)]
  · rw [davenportConstant_congr (AddEquiv.piUnique fun i : Fin 1 ↦ ZMod (n i)),
      Fin.default_eq_zero, davenportConstant_zmod, Fin.sum_univ_one]
    have := NeZero.pos (n 0)
    omega
  · let eqv : (∀ i : Fin 2, ZMod (n i)) ≃+ ZMod (n 0) × ZMod (n 1) :=
      { toFun := fun f ↦ (f 0, f 1)
        invFun := fun p ↦ Fin.cases p.1 (Fin.cases p.2 fun j ↦ j.elim0)
        left_inv := fun f ↦ funext (Fin.cases rfl (Fin.cases rfl fun j ↦ j.elim0))
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    rw [davenportConstant_congr eqv, davenportConstant_zmod_prod_of_dvd (hdvd 0 1 (by decide)),
      Fin.sum_univ_two]
    have := NeZero.pos (n 0)
    have := NeZero.pos (n 1)
    omega
  · omega

/-- Every finite additive abelian group $G$ whose canonical invariant-factor chain has length at
most $2$ satisfies $D(G) = D^*(G)$. -/
theorem davenportConstant_eq_invariantFactorDavenportBound_of_rank_le_two
    (G : Type*) [AddCommGroup G] [Finite G]
    (hr : (invariantFactors G).length ≤ 2) :
    davenportConstant G = invariantFactorDavenportBound G := by
  obtain ⟨e⟩ := nonempty_addEquiv_invariantFactors G
  have hd := isInvariantFactorChain_invariantFactors G
  have : ∀ i : Fin (invariantFactors G).length, NeZero (invariantFactors G)[i] :=
    fun i ↦ ⟨(hd.pos (List.getElem_mem i.2)).ne'⟩
  have hdvd : ∀ i j : Fin (invariantFactors G).length,
      i ≤ j → (invariantFactors G)[i] ∣ (invariantFactors G)[j] :=
    fun _ _ hij ↦ hd.dvd_of_le hij
  rw [davenportConstant_congr e, davenportConstant_pi_zmod_of_le_two hr _ hdvd,
    invariantFactorDavenportBound_def, list_sum_map_sub_one_eq_fin_sum]

/-- If a finite additive abelian group $G$ is isomorphic to $\prod_{i < r} \mathbb{Z}/n_i\mathbb{Z}$
with $1 < n_i$ and $n_i \mid n_j$ for all $i \le j$, then
$1 + \sum_{i < r} (n_i - 1) \le D(G)$, and equality holds whenever $r \le 2$ or $G$ is a finite
abelian $p$-group for some prime $p$. -/
theorem davenportConstant_chain_le_and_eq {G : Type*} [AddCommGroup G] [Finite G]
    {r : ℕ} {n : Fin r → ℕ} (hn1 : ∀ i, 1 < n i)
    (hdvd : ∀ i j : Fin r, i ≤ j → n i ∣ n j)
    (e : G ≃+ ∀ i : Fin r, ZMod (n i)) :
    (1 + ∑ i : Fin r, (n i - 1) ≤ davenportConstant G) ∧
      ((r ≤ 2 ∨ ∃ p : ℕ, Fact p.Prime ∧ IsAddPGroup p G) →
        davenportConstant G = 1 + ∑ i : Fin r, (n i - 1)) := by
  let d : List ℕ := List.ofFn n
  have hlen : d.length = r := List.length_ofFn
  have hd_chain : IsInvariantFactorChain d := by
    rw [isInvariantFactorChain_iff]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hn1 i
    · refine List.Pairwise.isChain (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_)
      have hi' : i < r := lt_of_lt_of_eq hi hlen
      have hj' : j < r := lt_of_lt_of_eq hj hlen
      simpa [d] using hdvd ⟨i, hi'⟩ ⟨j, hj'⟩ (Fin.mk_le_mk.mpr hij.le)
  have hget (i : Fin d.length) : n (i.cast hlen) = d[i] := by
    rcases i with ⟨i, hi⟩
    simp [d]
  have hput (j : Fin r) : d[j.cast hlen.symm] = n j := by
    rcases j with ⟨j, hj⟩
    simp [d]
  let e_ofFn : (∀ i : Fin r, ZMod (n i)) ≃+ ∀ i : Fin d.length, ZMod d[i] :=
    { toFun := fun f i ↦ ZMod.ringEquivCongr (hget i) (f (i.cast hlen))
      invFun := fun g j ↦ ZMod.ringEquivCongr (hput j) (g (j.cast hlen.symm))
      left_inv := fun f ↦ funext fun j ↦
        ringEquivCongr_trans_self (hget (j.cast hlen.symm)) (hput j) (f j)
      right_inv := fun g ↦ funext fun i ↦
        ringEquivCongr_trans_self (hput (i.cast hlen)) (hget i) (g i)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _ }
  have hinv : invariantFactors G = d :=
    invariantFactors_eq_iff.mpr ⟨hd_chain, ⟨e.trans e_ofFn⟩⟩
  have hbound : invariantFactorDavenportBound G = 1 + ∑ i : Fin r, (n i - 1) := by
    rw [invariantFactorDavenportBound_def, hinv]
    simp [d, List.sum_ofFn]
  refine ⟨hbound ▸ invariantFactorDavenportBound_le_davenportConstant G, fun hcase ↦ ?_⟩
  rw [← hbound]
  rcases hcase with hr | ⟨p, hp, hG⟩
  · exact davenportConstant_eq_invariantFactorDavenportBound_of_rank_le_two G
      (by simpa [hinv, d] using hr)
  · exact hG.davenportConstant_eq_invariantFactorDavenportBound hp.out

/-- Concrete non-prime-power rank-two evaluation:
$D(\mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}/12\mathbb{Z}) = 17$. -/
theorem davenportConstant_zmod_six_prod_zmod_twelve :
    davenportConstant (ZMod 6 × ZMod 12) = 17 := by
  simpa using davenportConstant_zmod_prod_of_dvd (n₁ := 6) (n₂ := 12) (by decide)

end Papers.arxiv_2607_02132
