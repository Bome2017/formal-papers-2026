module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duaa Abdullah, "Quantum Fractional Revival
   and Entanglement Entropy in Unitary Cayley Graphs", arXiv:2605.13645,
   https://arxiv.org/abs/2605.13645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2605_13645.Defs

/-!
# Laplacian Fractional Revival and Closed-Form `2p` Revival Times in Unitary Cayley Graphs

This module formalizes the Laplacian comparison and closed-form `2p` spectral and revival-time
results for unitary Cayley graphs `X_n`:

1. **Laplacian vs adjacency QFR**: `X_n` is `φ(n)`-regular for `2 ≤ n`, `L = φ(n) I - A`,
   `U_L(t) = exp(-i φ(n) t) conj(U_A(t))`, QFR and PST occur at identical times and vertex pairs
   under `L` and `A`, and the Laplacian eigenvalues are `φ(n) - λ_κ`.
2. **Spectrum and closed-form revival time for `n = 2p` (`p` odd prime)**: exact evaluation of
   `λ_κ` (repairing the swapped signs in the source statement and giving a counterexample at
   `n = 6`), exact trigonometric formulas for `U_A(t)_{w, 0}`, existence and minimality of the
   revival time `t^* = 2π / p`, repaired amplitudes `α = cos(2π / p)` and `β = i sin(2π / p)`
   (with a counterexample to `-i sin(2π / p)` at `n = 6`), the unitary `2 × 2` beam-splitter
   block `P(X)`, and explicit examples for `n = 6` and `n = 10`.

## Main declarations

* `Papers.arxiv_2605_13645.isRegularOfDegree_unitaryCayleyGraph`,
  `Papers.arxiv_2605_13645.laplacian_hasFractionalRevivalAt_iff`,
  `Papers.arxiv_2605_13645.laplacian_revival_amplitudes`,
  `Papers.arxiv_2605_13645.laplacian_hasPerfectStateTransferAt_iff`,
  `Papers.arxiv_2605_13645.laplacian_eigenvalue_eq`: regularity and Laplacian–adjacency QFR
  correspondence.
* `Papers.arxiv_2605_13645.eigenvalue_two_mul_prime`,
  `Papers.arxiv_2605_13645.eigenvalue_two_mul_prime_zero`,
  `Papers.arxiv_2605_13645.eigenvalue_two_mul_prime_mid`,
  `Papers.arxiv_2605_13645.eigenvalue_two_mul_prime_even`,
  `Papers.arxiv_2605_13645.eigenvalue_two_mul_prime_odd`,
  `Papers.arxiv_2605_13645.erratum_lem01eigs2p_counterexample_six`: repaired `2p` eigenvalue
  classification and `n = 6` counterexample.
* `Papers.arxiv_2605_13645.hasFractionalRevivalAt_two_mul_prime_iff`,
  `Papers.arxiv_2605_13645.exists_revival_two_mul_prime`,
  `Papers.arxiv_2605_13645.min_revival_time_two_mul_prime`,
  `Papers.arxiv_2605_13645.revival_amplitudes_two_mul_prime`,
  `Papers.arxiv_2605_13645.revival_mulVec_single_two_mul_prime`,
  `Papers.arxiv_2605_13645.beamSplitterBlock`,
  `Papers.arxiv_2605_13645.beamSplitterBlock_eq_submatrix`,
  `Papers.arxiv_2605_13645.beamSplitterBlock_unitary`,
  `Papers.arxiv_2605_13645.erratum_eqq01evolutionadj_counterexample_six`,
  `Papers.arxiv_2605_13645.erratum_Thm3revivaltime_counterexample_six`: closed-form minimum
  revival time `t^* = 2π / p`, amplitudes, unitary beam-splitter block, and `n = 6` counterexamples.

## Source correspondence

`Art05.tex` (`arXiv:2605.13645v1`):
* `\label{thm001Laplacian}`: `isRegularOfDegree_unitaryCayleyGraph`,
  `lapMatrix_unitaryCayleyGraph_eq_sub`, `laplacian_hasFractionalRevivalAt_iff`,
  `laplacian_revival_amplitudes`, `laplacian_hasPerfectStateTransferAt_iff`,
  `laplacian_eigenvalue_eq`, `revival_example_six`.
* `\label{lem01eigs2p}`: `eigenvalue_two_mul_prime`, `eigenvalue_two_mul_prime_zero`,
  `eigenvalue_two_mul_prime_mid`, `eigenvalue_two_mul_prime_even`, `eigenvalue_two_mul_prime_odd`,
  `erratum_lem01eigs2p_counterexample_six`.
* `\label{Thm2revivaltime}`, `\label{figtim02}`:
  `hasFractionalRevivalAt_two_mul_prime_iff`, `exists_revival_two_mul_prime`,
  `min_revival_time_two_mul_prime`, `revival_amplitudes_two_mul_prime`,
  `revival_mulVec_single_two_mul_prime`, `beamSplitterBlock`, `beamSplitterBlock_eq_submatrix`,
  `beamSplitterBlock_unitary`, `beamSplitterBlock_transmissivity_add_reflectivity`,
  `erratum_eqq01evolutionadj_counterexample_six`, `erratum_Thm3revivaltime_counterexample_six`.
* `\label{exn6}`, `\label{exn10}`: `revival_example_six`, `revival_example_ten`.

## Formalization Notes

* `\label{eqq01evolutionadj}`, `\label{eqq02evolutionadj}`: omit the minus sign in the exponent
  from `\label{eq:evolution}`; witnessed at `n = 6`, `t^* = 2π / 3` by
  `erratum_eqq01evolutionadj_counterexample_six`.
* `\label{lem01eigs2p}`: the piecewise display swaps `p - 1` vs `-(p - 1)` at `κ = p` vs `κ = 0`
  and swaps `1` vs `-1` between `gcd(κ, 2p) = 2` and `gcd(κ, 2p) = 1`. Repaired in
  `eigenvalue_two_mul_prime` with witness `erratum_lem01eigs2p_counterexample_six`.
* `\label{Thm3revivaltime}`: states `β = -i sin(2π / p)` instead of `+i sin(2π / p)` under
  `\label{eq:evolution}`. Repaired in `revival_amplitudes_two_mul_prime` with witness
  `erratum_Thm3revivaltime_counterexample_six`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2605_13645

/-! ### 1. Laplacian vs Adjacency Quantum Fractional Revival -/

section LaplacianQFR

/-- For `2 ≤ n`, `unitaryCayleyGraph n` is `n.totient`-regular. -/
theorem isRegularOfDegree_unitaryCayleyGraph {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    (SimpleGraph.unitaryCayleyGraph n).IsRegularOfDegree n.totient := by
  have hn1 : n ≠ 1 := by omega
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← ZMod.card_units_eq_totient n]
  symm
  refine Finset.card_bij (fun (u : (ZMod n)ˣ) _ ↦ v - (u : ZMod n)) ?_ ?_ ?_
  · intro u _
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.unitaryCayleyGraph_adj_of_ne_one hn1,
      sub_sub_cancel]
    exact u.isUnit
  · intro u₁ _ u₂ _ h
    exact Units.ext (sub_right_inj.mp h)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.unitaryCayleyGraph_adj_of_ne_one hn1] at hw
    obtain ⟨u, hu⟩ := hw
    exact ⟨u, Finset.mem_univ u, by rw [hu, sub_sub_cancel]⟩

/-- For `2 ≤ n`, the complex Laplacian matrix of `unitaryCayleyGraph n` satisfies
`L = φ(n) I - A`. -/
theorem lapMatrix_unitaryCayleyGraph_eq_sub {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    (SimpleGraph.unitaryCayleyGraph n).lapMatrix ℂ =
      (n.totient : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ) -
        (SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ := by
  rw [SimpleGraph.lapMatrix, (isRegularOfDegree_unitaryCayleyGraph hn).degMatrix_eq ℂ]
  ext i j
  simp [Matrix.natCast_apply, Matrix.one_apply]

/-- For `2 ≤ n`, the Laplacian evolution operator satisfies
`U_L(t) = exp(-i φ(n) t) • conj(U_A(t))`. -/
theorem hamiltonianEvolution_lapMatrix_unitaryCayleyGraph_eq {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (t : ℝ) :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph n).lapMatrix ℂ) t =
      Complex.exp (-Complex.I * (n.totient : ℂ) * (t : ℂ)) •
        (hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ) t).map star := by
  let G := SimpleGraph.unitaryCayleyGraph n
  rw [hamiltonianEvolution_def, lapMatrix_unitaryCayleyGraph_eq_sub hn, smul_sub, sub_eq_add_neg]
  have h1 : (-Complex.I * (t : ℂ)) • ((n.totient : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ)) =
      algebraMap ℂ (Matrix (ZMod n) (ZMod n) ℂ)
        (-Complex.I * (n.totient : ℂ) * (t : ℂ)) := by
    ext i j
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> ring
  have h2 : -((-Complex.I * (t : ℂ)) • G.adjMatrix ℂ) =
      (-Complex.I * ((-t : ℝ) : ℂ)) • G.adjMatrix ℂ := by
    ext i j
    simp
  have hcomm : Commute
      (algebraMap ℂ (Matrix (ZMod n) (ZMod n) ℂ) (-Complex.I * (n.totient : ℂ) * (t : ℂ)))
      ((-Complex.I * ((-t : ℝ) : ℂ)) • G.adjMatrix ℂ) :=
    Algebra.commute_algebraMap_left _ _
  have hexp := Matrix.exp_add_of_commute _ _ hcomm
  rw [h1, h2, hexp, Matrix.algebraMap_eq_diagonal, Matrix.exp_diagonal,
    ← hamiltonianEvolution_def, hamiltonianEvolution_adjMatrix_eq_quantumWalk_neg, neg_neg,
    ← map_star_hamiltonianEvolution_adjMatrix]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [G, Complex.exp_eq_exp_ℂ]
  · intro k _ hki
    simp [hki.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- For `2 ≤ n`, `unitaryCayleyGraph n` admits Laplacian QFR between `u` and `v` at time `t`
if and only if it admits adjacency QFR between `u` and `v` at time `t`. -/
theorem laplacian_hasFractionalRevivalAt_iff {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (u v : ZMod n) (t : ℝ) :
    HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph n).lapMatrix ℂ) u v t ↔
      HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ) u v t := by
  let G := SimpleGraph.unitaryCayleyGraph n
  have hL : (G.lapMatrix ℂ).IsHermitian := G.isHermitian_lapMatrix ℂ
  have hA : (G.adjMatrix ℂ).IsHermitian := G.isHermitian_adjMatrix ℂ
  rw [hasFractionalRevivalAt_iff_of_isHermitian hL, hasFractionalRevivalAt_iff_of_isHermitian hA]
  have hentry (x y : ZMod n) :
      ‖hamiltonianEvolution (G.lapMatrix ℂ) t x y‖ =
        ‖hamiltonianEvolution (G.adjMatrix ℂ) t x y‖ := by
    rw [hamiltonianEvolution_lapMatrix_unitaryCayleyGraph_eq hn t, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, norm_mul]
    have hphase : ‖Complex.exp (-Complex.I * (n.totient : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show -Complex.I * (n.totient : ℂ) * (t : ℂ) =
          ((-(n.totient : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hphase, one_mul, norm_star]
  have hne_iff : hamiltonianEvolution (G.lapMatrix ℂ) t v u ≠ 0 ↔
      hamiltonianEvolution (G.adjMatrix ℂ) t v u ≠ 0 := by
    rw [← norm_ne_zero_iff, hentry v u, norm_ne_zero_iff]
  rw [hentry u u, hentry v u, hne_iff]

/-- Relation between Laplacian and adjacency revival amplitudes in `unitaryCayleyGraph n`:
`α_L = exp(-i φ(n) t) * conj(α_A)` and `β_L = exp(-i φ(n) t) * conj(β_A)`. -/
theorem laplacian_revival_amplitudes {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (u v : ZMod n) (t : ℝ) :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph n).lapMatrix ℂ) t u u =
      Complex.exp (-Complex.I * (n.totient : ℂ) * (t : ℂ)) *
        star (hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ) t u u) ∧
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph n).lapMatrix ℂ) t v u =
      Complex.exp (-Complex.I * (n.totient : ℂ) * (t : ℂ)) *
        star (hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ) t v u) := by
  rw [hamiltonianEvolution_lapMatrix_unitaryCayleyGraph_eq hn t]
  simp

/-- Laplacian PST in `unitaryCayleyGraph n` coincides with adjacency PST. -/
theorem laplacian_hasPerfectStateTransferAt_iff {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (u v : ZMod n) (t : ℝ) :
    (HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph n).lapMatrix ℂ) u v t ∧
      hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph n).lapMatrix ℂ) t u u = 0) ↔
      (SimpleGraph.unitaryCayleyGraph n).HasPerfectStateTransferAt u v t := by
  rw [← hasFractionalRevivalAt_iff_hasPerfectStateTransferAt_of_diag_eq_zero,
    laplacian_hasFractionalRevivalAt_iff hn, (laplacian_revival_amplitudes hn u v t).1]
  simp [Complex.exp_ne_zero]

/-- Laplacian eigenvalues of `unitaryCayleyGraph n`: `L *ᵥ v_κ = (φ(n) - λ_κ) v_κ`. -/
theorem laplacian_eigenvalue_eq {n : ℕ} (hn : 2 ≤ n) [NeZero n] (κ : ZMod n) :
    (SimpleGraph.unitaryCayleyGraph n).lapMatrix ℂ *ᵥ fourierVec n κ =
      (((n.totient : ℤ) - eigenvalue n κ : ℤ) : ℂ) • fourierVec n κ := by
  rw [lapMatrix_unitaryCayleyGraph_eq_sub hn, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, adjMatrix_mulVec_fourierVec hn κ, ← sub_smul]
  congr 1
  push_cast
  ring

end LaplacianQFR

/-! ### 2. Spectrum and Revival Time for `n = 2p` (`p` Odd Prime) -/

section TwoMulPrimeRevival

private lemma two_mul_prime_totient {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    (2 * p).totient = p - 1 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  rw [Nat.totient_mul hcop, Nat.totient_two, one_mul, Nat.totient_prime hp]

/-- For an odd prime `p`, the `0`-th adjacency eigenvalue of `X_{2p}` is `p - 1`. -/
theorem eigenvalue_two_mul_prime_zero {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    eigenvalue (2 * p) 0 = ((p - 1 : ℕ) : ℤ) := by
  have : NeZero (2 * p) := ⟨by omega⟩
  rw [eigenvalue_eq_holder, ZMod.val_zero, Nat.gcd_zero_left, Nat.div_self (by omega),
    ArithmeticFunction.moebius_apply_one, Nat.totient_one, Nat.div_one, one_mul,
    two_mul_prime_totient hp hp2]

/-- For an odd prime `p`, the `p`-th adjacency eigenvalue of `X_{2p}` is `-(p - 1)`. -/
theorem eigenvalue_two_mul_prime_mid {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    eigenvalue (2 * p) (p : ZMod (2 * p)) = -((p - 1 : ℕ) : ℤ) := by
  have : NeZero (2 * p) := ⟨by omega⟩
  have hval : ((p : ZMod (2 * p))).val = p := ZMod.val_natCast_of_lt (by omega)
  have hgcd : Nat.gcd p (2 * p) = p := Nat.gcd_eq_left ⟨2, by ring⟩
  have hdiv : 2 * p / p = 2 := Nat.mul_div_left 2 hp.pos
  rw [eigenvalue_eq_holder, hval, hgcd, hdiv, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    Nat.totient_two, Nat.div_one, two_mul_prime_totient hp hp2, neg_one_mul]

/-- For an odd prime `p` and `κ : ZMod (2 * p)` with `2 ∣ κ.val` and `¬(p ∣ κ.val)`,
`eigenvalue (2 * p) κ = -1`. -/
theorem eigenvalue_two_mul_prime_even {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {κ : ZMod (2 * p)} (h2 : 2 ∣ κ.val) (hp_ndvd : ¬(p ∣ κ.val)) :
    eigenvalue (2 * p) κ = -1 := by
  have : NeZero (2 * p) := ⟨by omega⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hgcd2 : Nat.gcd κ.val 2 = 2 := Nat.gcd_eq_right h2
  have hgcdp : Nat.gcd κ.val p = 1 := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
  have hgcd : Nat.gcd κ.val (2 * p) = 2 := by
    rw [hcop.gcd_mul, hgcd2, hgcdp, mul_one]
  have hdiv : 2 * p / 2 = p := Nat.mul_div_right p two_pos
  rw [eigenvalue_eq_holder, hgcd, hdiv, ArithmeticFunction.moebius_apply_prime hp,
    two_mul_prime_totient hp hp2, Nat.totient_prime hp, Nat.div_self (Nat.sub_pos_of_lt hp.one_lt)]
  ring

/-- For an odd prime `p` and `κ : ZMod (2 * p)` with `¬(2 ∣ κ.val)` and `¬(p ∣ κ.val)`,
`eigenvalue (2 * p) κ = 1`. -/
theorem eigenvalue_two_mul_prime_odd {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {κ : ZMod (2 * p)} (h2 : ¬(2 ∣ κ.val)) (hp_ndvd : ¬(p ∣ κ.val)) :
    eigenvalue (2 * p) κ = 1 := by
  have : NeZero (2 * p) := ⟨by omega⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hgcd2 : Nat.gcd κ.val 2 = 1 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
  have hgcdp : Nat.gcd κ.val p = 1 := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
  have hgcd : Nat.gcd κ.val (2 * p) = 1 := by
    rw [hcop.gcd_mul, hgcd2, hgcdp, mul_one]
  have hmu : ArithmeticFunction.moebius (2 * p) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_prime hp]
    ring
  rw [eigenvalue_eq_holder, hgcd, Nat.div_one, hmu, Nat.div_self (by
    rw [two_mul_prime_totient hp hp2]; omega)]
  ring

private lemma not_dvd_of_ne_zero_of_ne_mid {p : ℕ} (hp2 : 2 < p) {w : ZMod (2 * p)}
    (hw0 : w ≠ 0) (hwp : w ≠ (p : ZMod (2 * p))) : ¬(p ∣ w.val) := by
  have : NeZero (2 * p) := ⟨by omega⟩
  rintro ⟨k, hk⟩
  have hlt : w.val < 2 * p := ZMod.val_lt w
  have hk_lt : k < 2 := by nlinarith
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact hw0 (ZMod.val_injective (2 * p) (by simpa using hk))
  · exact hwp (ZMod.val_injective (2 * p) (by
      rw [ZMod.val_natCast_of_lt (by omega)]
      simpa using hk))

/-- Piecewise formula for the adjacency eigenvalues of `X_{2p}` (`p` odd prime), repairing the
swapped signs in the source display: `λ_0 = p - 1`, `λ_p = -(p - 1)`, `λ_κ = -1` when
`2 ∣ κ.val` and `¬(p ∣ κ.val)`, and `λ_κ = 1` when `¬(2 ∣ κ.val)` and `¬(p ∣ κ.val)`. -/
theorem eigenvalue_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (κ : ZMod (2 * p)) :
    eigenvalue (2 * p) κ =
      if κ = 0 then ((p - 1 : ℕ) : ℤ)
      else if κ = (p : ZMod (2 * p)) then -((p - 1 : ℕ) : ℤ)
      else if 2 ∣ κ.val then -1
      else 1 := by
  have : NeZero (2 * p) := ⟨by omega⟩
  by_cases h0 : κ = 0
  · subst h0; simp [eigenvalue_two_mul_prime_zero hp hp2]
  · by_cases hpκ : κ = (p : ZMod (2 * p))
    · subst hpκ; simp [h0, eigenvalue_two_mul_prime_mid hp hp2]
    · have hp_ndvd : ¬(p ∣ κ.val) := not_dvd_of_ne_zero_of_ne_mid hp2 h0 hpκ
      by_cases h2 : 2 ∣ κ.val
      · simp [h0, hpκ, h2, eigenvalue_two_mul_prime_even hp hp2 h2 hp_ndvd]
      · simp [h0, hpκ, h2, eigenvalue_two_mul_prime_odd hp hp2 h2 hp_ndvd]

/-- Counterexample witnessing the swapped signs in the source `2p` eigenvalue formula at `p = 3`
(`n = 6`): `λ_0 = 2`, `λ_3 = -2`, `λ_2 = -1`, and `λ_1 = 1`. -/
theorem erratum_lem01eigs2p_counterexample_six :
    eigenvalue 6 0 = 2 ∧ eigenvalue 6 3 = -2 ∧ eigenvalue 6 2 = -1 ∧ eigenvalue 6 1 = 1 := by
  have hp : Nat.Prime 3 := by decide
  have hp2 : 2 < 3 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using eigenvalue_two_mul_prime_zero hp hp2
  · simpa using eigenvalue_two_mul_prime_mid hp hp2
  · simpa using eigenvalue_two_mul_prime_even hp hp2 (κ := (2 : ZMod 6)) (by decide) (by decide)
  · simpa using eigenvalue_two_mul_prime_odd hp hp2 (κ := (1 : ZMod 6)) (by decide) (by decide)

private noncomputable def twoMulPrimeIndexEquiv (p : ℕ) [NeZero p] [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) :
    Fin 2 × ZMod p ≃ ZMod (2 * p) :=
  Equiv.ofBijective
    (fun ab : Fin 2 × ZMod p ↦ ((ab.1.val * p + 2 * ab.2.val : ℕ) : ZMod (2 * p)))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      dsimp only at h
      have hdvd : ((2 * p : ℕ) : ℤ) ∣ ((a₁.val * p + 2 * b₁.val : ℕ) : ℤ) -
          ((a₂.val * p + 2 * b₂.val : ℕ) : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          Int.cast_natCast, h, sub_self]
      have hdvd2 : (2 : ℤ) ∣ ((a₁.val : ℤ) - (a₂.val : ℤ)) * (p : ℤ) := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨(p : ℤ) * q - (b₁.val : ℤ) + (b₂.val : ℤ), ?_⟩
        push_cast at hq
        linear_combination hq
      have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
      have hcopN : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hcop : IsCoprime (2 : ℤ) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcopN
      have ha_dvd : (2 : ℤ) ∣ (a₁.val : ℤ) - (a₂.val : ℤ) :=
        hcop.dvd_of_dvd_mul_right hdvd2
      have ha : a₁ = a₂ := by
        ext
        omega
      subst ha
      have hbdvd : (p : ℤ) ∣ (b₁.val : ℤ) - (b₂.val : ℤ) := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q, ?_⟩
        push_cast at hq
        linarith
      obtain ⟨r, hr⟩ := hbdvd
      have h1 := ZMod.val_lt b₁
      have h2 := ZMod.val_lt b₂
      have hr0 : r = 0 := by nlinarith
      have hb_val : b₁.val = b₂.val := by nlinarith
      exact Prod.ext rfl (ZMod.val_injective p hb_val),
      by simp [ZMod.card, mul_comm]⟩)

private lemma stdAddChar_twoMulPrimeIndexEquiv {p : ℕ} [NeZero p] [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) (a : Fin 2) (b : ZMod p) (w : ZMod (2 * p)) :
    ZMod.stdAddChar (twoMulPrimeIndexEquiv p hp hp2 (a, b) * w) =
      ((-1 : ℂ) ^ w.val) ^ a.val * ZMod.stdAddChar (b * (w.val : ZMod p)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp only [twoMulPrimeIndexEquiv, Equiv.ofBijective_apply]
  have hw : (w.val : ZMod (2 * p)) = w := ZMod.natCast_zmod_val w
  have hb : (b.val : ZMod p) = b := ZMod.natCast_zmod_val b
  conv_lhs => rw [← hw, ← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  conv_rhs => rw [← hb, ← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  have hexp : (2 * Real.pi * Complex.I * ((((a.val * p + 2 * b.val) * w.val : ℕ) : ℤ) : ℂ) /
      ((2 * p : ℕ) : ℂ)) =
      (a.val : ℂ) * ((w.val : ℂ) * (Real.pi * Complex.I)) +
        2 * Real.pi * Complex.I * (((b.val * w.val : ℕ) : ℤ) : ℂ) / (p : ℂ) := by
    push_cast
    field_simp
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma eigenvalue_twoMulPrimeIndexEquiv {p : ℕ} [NeZero p] [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) (a : Fin 2) (b : ZMod p) :
    eigenvalue (2 * p) (twoMulPrimeIndexEquiv p hp hp2 (a, b)) =
      if b = 0 then (if a = 0 then ((p - 1 : ℕ) : ℤ) else -((p - 1 : ℕ) : ℤ))
      else (if a = 0 then -1 else 1) := by
  rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
  · by_cases hb : b = 0
    · subst hb
      have hidx : twoMulPrimeIndexEquiv p hp hp2 (0, 0) = 0 := by
        simp [twoMulPrimeIndexEquiv]
      rw [hidx, eigenvalue_two_mul_prime_zero hp hp2]
      simp
    · have hval : (twoMulPrimeIndexEquiv p hp hp2 (0, b)).val = 2 * b.val := by
        simp only [twoMulPrimeIndexEquiv, Equiv.ofBijective_apply, Fin.val_zero, zero_mul,
          zero_add]
        exact ZMod.val_natCast_of_lt (by have := ZMod.val_lt b; omega)
      have h2 : 2 ∣ (twoMulPrimeIndexEquiv p hp hp2 (0, b)).val := ⟨b.val, hval⟩
      have hp_ndvd : ¬(p ∣ (twoMulPrimeIndexEquiv p hp hp2 (0, b)).val) := by
        rw [hval]
        intro hdvd
        have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦ by
          have := Nat.le_of_dvd two_pos h
          omega
        have hpb : p ∣ b.val := hcop.dvd_of_dvd_mul_left hdvd
        have hlt := ZMod.val_lt b
        have hb0 : b.val = 0 := Nat.eq_zero_of_dvd_of_lt hpb hlt
        exact hb (ZMod.val_injective p (by simpa using hb0))
      rw [eigenvalue_two_mul_prime_even hp hp2 h2 hp_ndvd]
      simp [hb]
  · by_cases hb : b = 0
    · subst hb
      have hidx : twoMulPrimeIndexEquiv p hp hp2 (1, 0) = (p : ZMod (2 * p)) := by
        simp [twoMulPrimeIndexEquiv]
      rw [hidx, eigenvalue_two_mul_prime_mid hp hp2]
      simp
    · have hval_mod : (twoMulPrimeIndexEquiv p hp hp2 (1, b)).val = (p + 2 * b.val) % (2 * p) := by
        simp only [twoMulPrimeIndexEquiv, Equiv.ofBijective_apply, Fin.val_one, one_mul,
          ZMod.val_natCast]
      have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
      have h2 : ¬(2 ∣ (twoMulPrimeIndexEquiv p hp hp2 (1, b)).val) := by
        rw [hval_mod, Nat.dvd_mod_iff ⟨p, rfl⟩]
        omega
      have hp_ndvd : ¬(p ∣ (twoMulPrimeIndexEquiv p hp hp2 (1, b)).val) := by
        rw [hval_mod, Nat.dvd_mod_iff ⟨2, mul_comm 2 p⟩, Nat.dvd_add_self_left]
        intro hdvd
        have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦ by
          have := Nat.le_of_dvd two_pos h
          omega
        have hpb : p ∣ b.val := hcop.dvd_of_dvd_mul_left hdvd
        have hb0 : b.val = 0 := Nat.eq_zero_of_dvd_of_lt hpb (ZMod.val_lt b)
        exact hb (ZMod.val_injective p (by simpa using hb0))
      rw [eigenvalue_two_mul_prime_odd hp hp2 h2 hp_ndvd]
      simp [hb]

/-- Closed-form Fourier expansion of `U_A(t)_{w, 0}` for `unitaryCayleyGraph (2 * p)` (`p` odd
prime) and arbitrary `w : ZMod (2 * p)`. -/
theorem hamiltonianEvolution_two_mul_prime_apply_zero {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) (t : ℝ) (w : ZMod (2 * p)) :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ) t w 0 =
      (1 / ((2 * p : ℕ) : ℂ)) *
        (Complex.exp (-Complex.I * (t : ℂ) * ((p - 1 : ℕ) : ℂ)) +
          (-1 : ℂ) ^ w.val * Complex.exp (Complex.I * (t : ℂ) * ((p - 1 : ℕ) : ℂ)) +
          ((if p ∣ w.val then (p : ℂ) else 0) - 1) *
            (Complex.exp (Complex.I * (t : ℂ)) +
              (-1 : ℂ) ^ w.val * Complex.exp (-Complex.I * (t : ℂ)))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by omega) t w 0, sub_zero]
  congr 1
  rw [← Equiv.sum_comp (twoMulPrimeIndexEquiv p hp hp2), Fintype.sum_prod_type]
  simp_rw [stdAddChar_twoMulPrimeIndexEquiv hp hp2, eigenvalue_twoMulPrimeIndexEquiv hp hp2]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Fin.isValue, ↓reduceIte,
    one_ne_zero]
  have hsum_b : ∑ b : ZMod p, ZMod.stdAddChar (b * (w.val : ZMod p)) =
      if p ∣ w.val then (p : ℂ) else 0 := by
    have hsum : ∑ b : ZMod p, ZMod.stdAddChar (b * (w.val : ZMod p)) =
        if (w.val : ZMod p) = 0 then (p : ℂ) else 0 := by
      simpa [ZMod.card] using
        AddChar.sum_mulShift (w.val : ZMod p) (ZMod.isPrimitive_stdAddChar p)
    rw [hsum]
    simp only [ZMod.natCast_eq_zero_iff]
  have hsum_ne : ∑ b ∈ Finset.univ.erase (0 : ZMod p),
      ZMod.stdAddChar (b * (w.val : ZMod p)) =
      (if p ∣ w.val then (p : ℂ) else 0) - 1 := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun b : ZMod p ↦ ZMod.stdAddChar (b * (w.val : ZMod p))) (Finset.mem_univ 0)
    simp only [zero_mul, AddChar.map_zero_eq_one, hsum_b] at hadd
    exact eq_sub_of_add_eq' hadd
  have split_sum (f : ZMod p → ℂ) :
      ∑ b : ZMod p, f b = f 0 + ∑ b ∈ Finset.univ.erase 0, f b :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
  have h0_sum : ∑ b : ZMod p,
      Complex.exp (-Complex.I * (t : ℂ) *
        ((if b = 0 then ((p - 1 : ℕ) : ℤ) else -1 : ℤ) : ℂ)) *
        ZMod.stdAddChar (b * (w.val : ZMod p)) =
      Complex.exp (-Complex.I * (t : ℂ) * ((p - 1 : ℕ) : ℂ)) +
        Complex.exp (Complex.I * (t : ℂ)) * ((if p ∣ w.val then (p : ℂ) else 0) - 1) := by
    rw [split_sum]
    simp only [↓reduceIte, zero_mul, AddChar.map_zero_eq_one, mul_one]
    congr 1
    rw [← hsum_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    simp [hb0]
  have h1_sum : ∑ b : ZMod p,
      Complex.exp (-Complex.I * (t : ℂ) *
        ((if b = 0 then -((p - 1 : ℕ) : ℤ) else 1 : ℤ) : ℂ)) *
        ZMod.stdAddChar (b * (w.val : ZMod p)) =
      Complex.exp (Complex.I * (t : ℂ) * ((p - 1 : ℕ) : ℂ)) +
        Complex.exp (-Complex.I * (t : ℂ)) * ((if p ∣ w.val then (p : ℂ) else 0) - 1) := by
    rw [split_sum]
    simp only [↓reduceIte, zero_mul, AddChar.map_zero_eq_one, mul_one, Int.cast_neg,
      Int.cast_natCast, mul_neg]
    congr 1
    · congr 1
      ring
    · rw [← hsum_ne, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      simp [hb0]
  have hpull : ∑ x : ZMod p,
      Complex.exp (-Complex.I * (t : ℂ) *
        ((if x = 0 then -((p - 1 : ℕ) : ℤ) else 1 : ℤ) : ℂ)) *
        ((-1 : ℂ) ^ w.val * ZMod.stdAddChar (x * (w.val : ZMod p))) =
      (-1 : ℂ) ^ w.val * ∑ x : ZMod p,
        Complex.exp (-Complex.I * (t : ℂ) *
          ((if x = 0 then -((p - 1 : ℕ) : ℤ) else 1 : ℤ) : ℂ)) *
          ZMod.stdAddChar (x * (w.val : ZMod p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [h0_sum, hpull, h1_sum]
  ring

private lemma exp_neg_I_add_exp_I (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ)) =
      (2 * Real.cos θ : ℂ) := by
  have h := Complex.two_cos θ
  rw [show ((θ : ℂ) * Complex.I : ℂ) = Complex.I * (θ : ℂ) by ring,
    show -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) by ring] at h
  push_cast
  linear_combination -h

private lemma exp_neg_I_sub_exp_I (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) =
      -Complex.I * (2 * Complex.sin (θ : ℂ)) := by
  have h := Complex.two_sin θ
  rw [show ((θ : ℂ) * Complex.I : ℂ) = Complex.I * (θ : ℂ) by ring,
    show -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) by ring] at h
  calc
    Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))
        = -Complex.I * ((Complex.exp (-Complex.I * (θ : ℂ)) -
            Complex.exp (Complex.I * (θ : ℂ))) * Complex.I) := by
          linear_combination (Complex.exp (-Complex.I * (θ : ℂ)) -
            Complex.exp (Complex.I * (θ : ℂ))) * Complex.I_sq
    _ = -Complex.I * (2 * Complex.sin (θ : ℂ)) := by rw [← h]

/-- Exact diagonal entry `U_A(t)_{0, 0} = (cos((p - 1) t) + (p - 1) cos t) / p` for `X_{2p}`
(`p` odd prime). -/
theorem hamiltonianEvolution_two_mul_prime_diag {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) (t : ℝ) :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ) t 0 0 =
      (((Real.cos ((p - 1 : ℕ) * t) + (p - 1 : ℕ) * Real.cos t) / p : ℝ) : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [hamiltonianEvolution_two_mul_prime_apply_zero hp hp2 t 0]
  simp only [ZMod.val_zero, pow_zero, one_mul, dvd_zero, ↓reduceIte]
  have h1 : -Complex.I * (t : ℂ) * ((p - 1 : ℕ) : ℂ) =
      -Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ) := by push_cast; ring
  have h2 : Complex.I * (t : ℂ) * ((p - 1 : ℕ) : ℂ) =
      Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ) := by push_cast; ring
  have hadd2 : Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-Complex.I * (t : ℂ)) =
      (2 * Real.cos t : ℂ) := by
    linear_combination exp_neg_I_add_exp_I t
  rw [h1, h2, exp_neg_I_add_exp_I, hadd2]
  have hp1 : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
  push_cast
  rw [hp1]
  field_simp

/-- Exact antipodal entry `U_A(t)_{p, 0} = i ((p - 1) sin t - sin((p - 1) t)) / p` for
`X_{2p}` (`p` odd prime). -/
theorem hamiltonianEvolution_two_mul_prime_antipodal {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) (t : ℝ) :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ) t
        (p : ZMod (2 * p)) 0 =
      Complex.I * ((((p - 1 : ℕ) * Real.sin t - Real.sin ((p - 1 : ℕ) * t)) / p : ℝ) : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hval : ((p : ZMod (2 * p))).val = p := ZMod.val_natCast_of_lt (by omega)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rw [hamiltonianEvolution_two_mul_prime_apply_zero hp hp2 t (p : ZMod (2 * p)), hval,
    hp_odd.neg_one_pow]
  simp only [dvd_refl, ↓reduceIte]
  have h1 : -Complex.I * (t : ℂ) * ((p - 1 : ℕ) : ℂ) =
      -Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ) := by push_cast; ring
  have h2 : Complex.I * (t : ℂ) * ((p - 1 : ℕ) : ℂ) =
      Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2]
  have hsub1 : Complex.exp (-Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ)) +
      (-1 : ℂ) * Complex.exp (Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ)) =
      -Complex.I * (2 * Complex.sin (((p - 1 : ℕ) * t : ℝ) : ℂ)) := by
    linear_combination exp_neg_I_sub_exp_I ((p - 1 : ℕ) * t)
  have hsub2 : Complex.exp (Complex.I * (t : ℂ)) +
      (-1 : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) =
      Complex.I * (2 * Complex.sin (t : ℂ)) := by
    linear_combination -exp_neg_I_sub_exp_I t
  rw [hsub1, hsub2]
  have hp1 : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
  push_cast
  rw [hp1]
  field_simp
  ring

/-- Exact off-support entry `U_A(t)_{w, 0}` at even `w ∉ {0, p}` in `X_{2p}` (`p` odd prime). -/
theorem hamiltonianEvolution_two_mul_prime_off_even {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) (t : ℝ) {w : ZMod (2 * p)} (hw0 : w ≠ 0)
    (hwp : w ≠ (p : ZMod (2 * p))) (h2 : 2 ∣ w.val) :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ) t w 0 =
      (((Real.cos ((p - 1 : ℕ) * t) - Real.cos t) / p : ℝ) : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hndvd : ¬(p ∣ w.val) := not_dvd_of_ne_zero_of_ne_mid hp2 hw0 hwp
  have heven : Even w.val := even_iff_two_dvd.mpr h2
  rw [hamiltonianEvolution_two_mul_prime_apply_zero hp hp2 t w, heven.neg_one_pow]
  simp only [hndvd, ↓reduceIte]
  have h1 : -Complex.I * (t : ℂ) * ((p - 1 : ℕ) : ℂ) =
      -Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ) := by push_cast; ring
  have h2' : Complex.I * (t : ℂ) * ((p - 1 : ℕ) : ℂ) =
      Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2']
  have hadd1 : Complex.exp (-Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ)) +
      (1 : ℂ) * Complex.exp (Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ)) =
      (2 * Real.cos ((p - 1 : ℕ) * t) : ℂ) := by
    linear_combination exp_neg_I_add_exp_I ((p - 1 : ℕ) * t)
  have hadd2 : Complex.exp (Complex.I * (t : ℂ)) +
      (1 : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) =
      (2 * Real.cos t : ℂ) := by
    linear_combination exp_neg_I_add_exp_I t
  rw [hadd1, hadd2]
  push_cast
  field_simp
  ring

/-- Exact off-support entry `U_A(t)_{w, 0}` at odd `w ∉ {0, p}` in `X_{2p}` (`p` odd prime). -/
theorem hamiltonianEvolution_two_mul_prime_off_odd {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) (t : ℝ) {w : ZMod (2 * p)} (hw0 : w ≠ 0)
    (hwp : w ≠ (p : ZMod (2 * p))) (h2 : ¬(2 ∣ w.val)) :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ) t w 0 =
      -Complex.I * (((Real.sin ((p - 1 : ℕ) * t) + Real.sin t) / p : ℝ) : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hndvd : ¬(p ∣ w.val) := not_dvd_of_ne_zero_of_ne_mid hp2 hw0 hwp
  have hodd : Odd w.val := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2)
  rw [hamiltonianEvolution_two_mul_prime_apply_zero hp hp2 t w, hodd.neg_one_pow]
  simp only [hndvd, ↓reduceIte]
  have h1 : -Complex.I * (t : ℂ) * ((p - 1 : ℕ) : ℂ) =
      -Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ) := by push_cast; ring
  have h2' : Complex.I * (t : ℂ) * ((p - 1 : ℕ) : ℂ) =
      Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2']
  have hsub1 : Complex.exp (-Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ)) +
      (-1 : ℂ) * Complex.exp (Complex.I * (((p - 1 : ℕ) * t : ℝ) : ℂ)) =
      -Complex.I * (2 * Complex.sin (((p - 1 : ℕ) * t : ℝ) : ℂ)) := by
    linear_combination exp_neg_I_sub_exp_I ((p - 1 : ℕ) * t)
  have hsub2 : Complex.exp (Complex.I * (t : ℂ)) +
      (-1 : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) =
      Complex.I * (2 * Complex.sin (t : ℂ)) := by
    linear_combination -exp_neg_I_sub_exp_I t
  rw [hsub1, hsub2]
  have hp1 : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
  push_cast
  rw [hp1]
  field_simp
  ring

/-- Complete characterization of QFR times `t` between `(0, p)` in `X_{2p}` (`p` odd prime):
QFR occurs at `t` iff `t = k * (2π / p)` for some positive integer `k` not divisible by `p`. -/
theorem hasFractionalRevivalAt_two_mul_prime_iff {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) (t : ℝ) :
    HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
        0 (p : ZMod (2 * p)) t ↔
      ∃ k : ℕ, 0 < k ∧ ¬(p ∣ k) ∧ t = (k : ℝ) * (2 * Real.pi / p) := by
  let G := SimpleGraph.unitaryCayleyGraph (2 * p)
  have hH : (G.adjMatrix ℂ).IsHermitian := G.isHermitian_adjMatrix ℂ
  have hne0p : (0 : ZMod (2 * p)) ≠ (p : ZMod (2 * p)) := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  rw [hasFractionalRevivalAt_iff_of_isHermitian hH]
  constructor
  · rintro ⟨_, ht_pos, hnorm, hβ_ne⟩
    have hmul : hamiltonianEvolution (G.adjMatrix ℂ) t *ᵥ Pi.single 0 1 =
        hamiltonianEvolution (G.adjMatrix ℂ) t 0 0 • Pi.single 0 1 +
          hamiltonianEvolution (G.adjMatrix ℂ) t (p : ZMod (2 * p)) 0 •
            Pi.single (p : ZMod (2 * p)) 1 :=
      (hamiltonianEvolution_mulVec_single_eq_add_iff hH t hne0p _ _).mpr ⟨rfl, rfl, hnorm⟩
    have hval1 : (1 : ZMod (2 * p)).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (n := 2 * p) (a := 1) (by omega)
    have hval2 : (2 : ZMod (2 * p)).val = 2 := by
      simpa using ZMod.val_natCast_of_lt (n := 2 * p) (a := 2) (by omega)
    have h10 : (1 : ZMod (2 * p)) ≠ 0 := fun h ↦ by
      have := congrArg ZMod.val h
      rw [ZMod.val_zero, hval1] at this; omega
    have h1p : (1 : ZMod (2 * p)) ≠ (p : ZMod (2 * p)) := fun h ↦ by
      have := congrArg ZMod.val h
      rw [hval1, ZMod.val_natCast_of_lt (by omega)] at this; omega
    have h20 : (2 : ZMod (2 * p)) ≠ 0 := fun h ↦ by
      have := congrArg ZMod.val h
      rw [ZMod.val_zero, hval2] at this; omega
    have h2p : (2 : ZMod (2 * p)) ≠ (p : ZMod (2 * p)) := fun h ↦ by
      have := congrArg ZMod.val h
      rw [hval2, ZMod.val_natCast_of_lt (by omega)] at this; omega
    have h1_zero : hamiltonianEvolution (G.adjMatrix ℂ) t (1 : ZMod (2 * p)) 0 = 0 := by
      have h := congrFun hmul 1
      simpa [Matrix.mulVec_single_one, Matrix.col_apply, h10, h1p] using h
    have h2_zero : hamiltonianEvolution (G.adjMatrix ℂ) t (2 : ZMod (2 * p)) 0 = 0 := by
      have h := congrFun hmul 2
      simpa [Matrix.mulVec_single_one, Matrix.col_apply, h20, h2p] using h
    have h1_ndvd : ¬(2 ∣ (1 : ZMod (2 * p)).val) := by
      rw [hval1]; decide
    have h2_dvd : 2 ∣ (2 : ZMod (2 * p)).val := by
      rw [hval2]
    rw [hamiltonianEvolution_two_mul_prime_off_odd hp hp2 t h10 h1p h1_ndvd] at h1_zero
    rw [hamiltonianEvolution_two_mul_prime_off_even hp hp2 t h20 h2p h2_dvd] at h2_zero
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hsin_eq : Real.sin ((p - 1 : ℕ) * t) = -Real.sin t := by
      have h := Complex.ofReal_inj.mp (mul_eq_zero.mp h1_zero |>.resolve_left
        (neg_ne_zero.mpr Complex.I_ne_zero))
      rw [div_eq_zero_iff, or_iff_left hpR] at h
      linarith
    have hcos_eq : Real.cos ((p - 1 : ℕ) * t) = Real.cos t := by
      have h := Complex.ofReal_inj.mp h2_zero
      rw [div_eq_zero_iff, or_iff_left hpR] at h
      linarith
    have hcos_pt : Real.cos (p * t) = 1 := by
      have hpt : (p : ℝ) * t = (p - 1 : ℕ) * t + t := by
        rw [Nat.cast_sub hp.pos, Nat.cast_one]
        ring
      rw [hpt, Real.cos_add, hcos_eq, hsin_eq]
      linear_combination Real.cos_sq_add_sin_sq t
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hcos_pt
    have hm_pos : 0 < m := by
      have hpi : 0 < 2 * Real.pi := by positivity
      have hpt : 0 < (p : ℝ) * t := by positivity
      have hmR : (0 : ℝ) < m := by
        by_contra hle
        push Not at hle
        have hle0 : (m : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hpi.le
        linarith
      exact Int.cast_pos.mp hmR
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    have hk_pos : 0 < k := by omega
    have ht_eq : t = (k : ℝ) * (2 * Real.pi / p) := by
      push_cast at hm
      rw [show (k : ℝ) * (2 * Real.pi / p) = ((k : ℝ) * (2 * Real.pi)) / p by ring,
        eq_div_iff hpR]
      linarith
    refine ⟨k, hk_pos, ?_, ht_eq⟩
    intro hpk
    obtain ⟨q, rfl⟩ := hpk
    apply hβ_ne
    rw [hamiltonianEvolution_two_mul_prime_antipodal hp hp2 t]
    have hsub : ((p - 1 : ℕ) : ℝ) * t = (p : ℝ) * t - t := by
      rw [Nat.cast_sub hp.pos, Nat.cast_one]
      ring
    have hsin1 : Real.sin t = 0 := by
      rw [ht_eq, Nat.cast_mul, show (p * q : ℝ) * (2 * Real.pi / p) =
          ((2 * q : ℕ) : ℝ) * Real.pi by push_cast; field_simp [hpR]]
      exact Real.sin_nat_mul_pi (2 * q)
    have hsin2 : Real.sin ((p - 1 : ℕ) * t) = 0 := by
      rw [hsub, ht_eq, Nat.cast_mul,
        show (p : ℝ) * ((p * q : ℝ) * (2 * Real.pi / p)) - (p * q : ℝ) * (2 * Real.pi / p) =
          ((2 * (p * q - q) : ℕ) : ℝ) * Real.pi by
        have hle : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle, Nat.cast_mul]
        field_simp [hpR]]
      exact Real.sin_nat_mul_pi (2 * (p * q - q))
    simp [hsin1, hsin2]
  · rintro ⟨k, hk_pos, hpk, rfl⟩
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have ht_pos : 0 < (k : ℝ) * (2 * Real.pi / p) := by positivity
    have hcos_sub : Real.cos ((p - 1 : ℕ) * ((k : ℝ) * (2 * Real.pi / p))) =
        Real.cos (2 * Real.pi * k / p) := by
      rw [Nat.cast_sub hp.pos, Nat.cast_one]
      have harg : ((p : ℝ) - 1) * ((k : ℝ) * (2 * Real.pi / p)) =
          ((2 * k : ℕ) : ℝ) * Real.pi - 2 * Real.pi * k / p := by
        push_cast
        field_simp [hpR]
      rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi,
        show (-1 : ℝ) ^ (2 * k) = ((-1 : ℝ) ^ 2) ^ k by rw [← pow_mul]]
      norm_num
    have hsin_sub : Real.sin ((p - 1 : ℕ) * ((k : ℝ) * (2 * Real.pi / p))) =
        -Real.sin (2 * Real.pi * k / p) := by
      rw [Nat.cast_sub hp.pos, Nat.cast_one]
      have harg : ((p : ℝ) - 1) * ((k : ℝ) * (2 * Real.pi / p)) =
          ((2 * k : ℕ) : ℝ) * Real.pi - 2 * Real.pi * k / p := by
        push_cast
        field_simp [hpR]
      rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
        show (-1 : ℝ) ^ (2 * k) = ((-1 : ℝ) ^ 2) ^ k by rw [← pow_mul]]
      norm_num
    have hdiag : hamiltonianEvolution (G.adjMatrix ℂ) ((k : ℝ) * (2 * Real.pi / p)) 0 0 =
        (Real.cos (2 * Real.pi * k / p) : ℂ) := by
      rw [hamiltonianEvolution_two_mul_prime_diag hp hp2, hcos_sub]
      have hcos_k : Real.cos ((k : ℝ) * (2 * Real.pi / p)) = Real.cos (2 * Real.pi * k / p) := by
        ring_nf
      rw [hcos_k]
      congr 1
      rw [Nat.cast_sub hp.pos, Nat.cast_one]
      field_simp [hpR]
      ring
    have hant : hamiltonianEvolution (G.adjMatrix ℂ) ((k : ℝ) * (2 * Real.pi / p))
        (p : ZMod (2 * p)) 0 = Complex.I * (Real.sin (2 * Real.pi * k / p) : ℂ) := by
      rw [hamiltonianEvolution_two_mul_prime_antipodal hp hp2, hsin_sub]
      have hsin_k : Real.sin ((k : ℝ) * (2 * Real.pi / p)) = Real.sin (2 * Real.pi * k / p) := by
        ring_nf
      rw [hsin_k]
      congr 2
      rw [Nat.cast_sub hp.pos, Nat.cast_one]
      field_simp [hpR]
      ring
    refine ⟨hne0p, ht_pos, ?_, ?_⟩
    · rw [hdiag, hant, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq _
    · rw [hant, mul_ne_zero_iff]
      refine ⟨Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr ?_⟩
      intro hsin
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
      have hm_eq : (2 * k : ℤ) = m * p := by
        have h1 : (2 * Real.pi * k / p : ℝ) = m * Real.pi := hm.symm
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have h2 : (2 * (k : ℝ) : ℝ) = (m : ℝ) * (p : ℝ) := by
          field_simp [hpR] at h1 ⊢
          linarith
        exact_mod_cast h2
      have hpk_mul : p ∣ 2 * k := by
        have : (p : ℤ) ∣ (2 * k : ℤ) := ⟨m, by rw [hm_eq, mul_comm]⟩
        exact Int.ofNat_dvd.mp this
      have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦ by
        have := Nat.le_of_dvd two_pos h
        omega
      exact hpk (hcop.dvd_of_dvd_mul_left hpk_mul)

/-- Existence of QFR between `(0, p)` in `X_{2p}` (`p` odd prime) at `t^* = 2π / p`. -/
theorem exists_revival_two_mul_prime {p : ℕ} [NeZero (2 * p)] (hp : p.Prime) (hp2 : 2 < p) :
    HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      0 (p : ZMod (2 * p)) (2 * Real.pi / p) := by
  rw [hasFractionalRevivalAt_two_mul_prime_iff hp hp2]
  exact ⟨1, Nat.one_pos, hp.not_dvd_one, by simp⟩

/-- Minimality of the revival time `t^* = 2π / p` among all positive QFR times between `(0, p)`
in `X_{2p}` (`p` odd prime). -/
theorem min_revival_time_two_mul_prime {p : ℕ} [NeZero (2 * p)] (hp : p.Prime) (hp2 : 2 < p)
    {t : ℝ} (ht : HasFractionalRevivalAt
      ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ) 0 (p : ZMod (2 * p)) t) :
    2 * Real.pi / p ≤ t := by
  obtain ⟨k, hk_pos, _, rfl⟩ := (hasFractionalRevivalAt_two_mul_prime_iff hp hp2 t).mp ht
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
  have hpi : 0 ≤ 2 * Real.pi / p := by positivity
  simpa using mul_le_mul_of_nonneg_right hk1 hpi

/-- Exact revival amplitudes at `t^* = 2π / p` in `X_{2p}` (`p` odd prime):
`α = cos(2π / p)` and `β = +i sin(2π / p)`. -/
theorem revival_amplitudes_two_mul_prime {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) :
    let U := hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      (2 * Real.pi / p)
    U 0 0 = (Real.cos (2 * Real.pi / p) : ℂ) ∧
    U (p : ZMod (2 * p)) (p : ZMod (2 * p)) = (Real.cos (2 * Real.pi / p) : ℂ) ∧
    U (p : ZMod (2 * p)) 0 = Complex.I * (Real.sin (2 * Real.pi / p) : ℂ) ∧
    U 0 (p : ZMod (2 * p)) = Complex.I * (Real.sin (2 * Real.pi / p) : ℂ) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcos_sub : Real.cos ((p - 1 : ℕ) * (2 * Real.pi / p)) = Real.cos (2 * Real.pi / p) := by
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
    have harg : ((p : ℝ) - 1) * (2 * Real.pi / p) = 2 * Real.pi - 2 * Real.pi / p := by
      field_simp [hpR]
    rw [harg, Real.cos_two_pi_sub]
  have hsin_sub : Real.sin ((p - 1 : ℕ) * (2 * Real.pi / p)) = -Real.sin (2 * Real.pi / p) := by
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
    have harg : ((p : ℝ) - 1) * (2 * Real.pi / p) = 2 * Real.pi - 2 * Real.pi / p := by
      field_simp [hpR]
    rw [harg, Real.sin_two_pi_sub]
  have h00 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      (2 * Real.pi / p) 0 0 = (Real.cos (2 * Real.pi / p) : ℂ) := by
    rw [hamiltonianEvolution_two_mul_prime_diag hp hp2, hcos_sub]
    congr 1
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
    field_simp [hpR]
    ring
  have hp0 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      (2 * Real.pi / p) (p : ZMod (2 * p)) 0 =
      Complex.I * (Real.sin (2 * Real.pi / p) : ℂ) := by
    rw [hamiltonianEvolution_two_mul_prime_antipodal hp hp2, hsin_sub]
    congr 2
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
    field_simp [hpR]
    ring
  have hpp : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      (2 * Real.pi / p) (p : ZMod (2 * p)) (p : ZMod (2 * p)) =
      (Real.cos (2 * Real.pi / p) : ℂ) := by
    have ht := hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_translate (by omega)
      (2 * Real.pi / p) (0 : ZMod (2 * p)) 0 (p : ZMod (2 * p))
    rw [zero_add] at ht
    rwa [ht]
  have h0p : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      (2 * Real.pi / p) 0 (p : ZMod (2 * p)) =
      Complex.I * (Real.sin (2 * Real.pi / p) : ℂ) := by
    have ht := hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_translate (by omega)
      (2 * Real.pi / p) (p : ZMod (2 * p)) 0 (p : ZMod (2 * p))
    have h2p0 : (p : ZMod (2 * p)) + (p : ZMod (2 * p)) = 0 := by
      have h := ZMod.natCast_self (2 * p)
      push_cast at h
      linear_combination h
    rw [zero_add, h2p0] at ht
    rwa [ht]
  exact ⟨h00, hpp, hp0, h0p⟩

/-- Action of `U_A(2π / p)` on the antipodal basis vectors `e_0` and `e_p`:
the evolution operator preserves `span{e_0, e_p}` with matrix `beamSplitterBlock p`. -/
theorem revival_mulVec_single_two_mul_prime {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) :
    let U := hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      (2 * Real.pi / p)
    U *ᵥ Pi.single (0 : ZMod (2 * p)) 1 =
      (Real.cos (2 * Real.pi / p) : ℂ) • Pi.single 0 1 +
        (Complex.I * (Real.sin (2 * Real.pi / p) : ℂ)) • Pi.single (p : ZMod (2 * p)) 1 ∧
    U *ᵥ Pi.single (p : ZMod (2 * p)) 1 =
      (Complex.I * (Real.sin (2 * Real.pi / p) : ℂ)) • Pi.single 0 1 +
        (Real.cos (2 * Real.pi / p) : ℂ) • Pi.single (p : ZMod (2 * p)) 1 := by
  let G := SimpleGraph.unitaryCayleyGraph (2 * p)
  have hH : (G.adjMatrix ℂ).IsHermitian := G.isHermitian_adjMatrix ℂ
  have hne : (0 : ZMod (2 * p)) ≠ (p : ZMod (2 * p)) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hnorm :
      ‖(Real.cos (2 * Real.pi / p) : ℂ)‖ ^ 2 +
        ‖Complex.I * (Real.sin (2 * Real.pi / p) : ℂ)‖ ^ 2 = 1 := by
    simp only [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq _
  obtain ⟨h00, hpp, hp0, h0p⟩ := revival_amplitudes_two_mul_prime hp hp2
  refine ⟨?_, ?_⟩
  · exact (hamiltonianEvolution_mulVec_single_eq_add_iff hH (2 * Real.pi / p) hne _ _).mpr
      ⟨h00, hp0, hnorm⟩
  · rw [add_comm]
    exact (hamiltonianEvolution_mulVec_single_eq_add_iff hH (2 * Real.pi / p) hne.symm _ _).mpr
      ⟨hpp, h0p, by linarith⟩

/-- Counterexample at `n = 6`, `t^* = 2π / 3` witnessing the omitted minus sign in
`\label{eqq01evolutionadj}` and `\label{eqq02evolutionadj}`: under `\label{eq:evolution}`,
`U_A(t^*)_{3, 0} = i √3 / 2`, whereas the positive-exponent sum equals `-i √3 / 2`. -/
theorem erratum_eqq01evolutionadj_counterexample_six :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ) (2 * Real.pi / 3) 3 0 ≠
      (1 / (6 : ℂ)) * ∑ κ : ZMod 6,
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) * (eigenvalue 6 κ : ℂ)) *
          ZMod.stdAddChar (κ * (3 - 0)) := by
  have hp : Nat.Prime 3 := by decide
  have hp2 : 2 < 3 := by decide
  have hpos : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
      (2 * Real.pi / 3) 3 0 = Complex.I * (Real.sin (2 * Real.pi / 3) : ℂ) := by
    simpa using (revival_amplitudes_two_mul_prime hp hp2).2.2.1
  have h03 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
      (2 * Real.pi / 3) 0 3 = Complex.I * (Real.sin (2 * Real.pi / 3) : ℂ) := by
    simpa using (revival_amplitudes_two_mul_prime hp hp2).2.2.2
  have hneg : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
      (-(2 * Real.pi / 3)) 3 0 =
      star (hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
        (2 * Real.pi / 3) 0 3) := by
    have hH := (SimpleGraph.unitaryCayleyGraph 6).isHermitian_adjMatrix ℂ
    rw [← hamiltonianEvolution_conjTranspose hH, Matrix.conjTranspose_apply]
  have hrhs : (1 / (6 : ℂ)) * ∑ κ : ZMod 6,
      Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) * (eigenvalue 6 κ : ℂ)) *
        ZMod.stdAddChar (κ * (3 - 0)) =
      hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
        (-(2 * Real.pi / 3)) 3 0 := by
    rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by decide)]
    congr 1
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    push_cast
    ring_nf
  rw [hrhs, hneg, h03, hpos]
  have hsin : 0 < Real.sin (2 * Real.pi / 3) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
    positivity
  intro heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_im] at him
  linarith

/-- Counterexample at `p = 3` (`n = 6`, `t^* = 2π / 3`) to the source formula `β = -i sin(2π / p)`:
the true entry is `+i √3 / 2 ≠ -i √3 / 2`. -/
theorem erratum_Thm3revivaltime_counterexample_six :
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ) (2 * Real.pi / 3) 3 0 =
      Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) ∧
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ) (2 * Real.pi / 3) 3 0 ≠
      -Complex.I * (Real.sin (2 * Real.pi / 3) : ℂ) := by
  have hp : Nat.Prime 3 := by decide
  have hp2 : 2 < 3 := by decide
  have h := (revival_amplitudes_two_mul_prime hp hp2).2.2.1
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hent : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
      (2 * Real.pi / 3) 3 0 = Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    simpa [hsin] using h
  refine ⟨hent, ?_⟩
  rw [hent, hsin]
  intro heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im] at him
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Effective `2 × 2` optical beam-splitter matrix `P(X)` on the antipodal subspace `{0, p}`
at time `t^* = 2π / p`. -/
noncomputable def beamSplitterBlock (p : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (Real.cos (2 * Real.pi / p) : ℂ) else Complex.I * (Real.sin (2 * Real.pi / p) : ℂ)

/-- Definitional expansion of `beamSplitterBlock`. -/
theorem beamSplitterBlock_def (p : ℕ) :
    beamSplitterBlock p = Matrix.of fun i j : Fin 2 ↦
      if i = j then (Real.cos (2 * Real.pi / p) : ℂ)
      else Complex.I * (Real.sin (2 * Real.pi / p) : ℂ) :=
  rfl

/-- Entrywise evaluation of `beamSplitterBlock`. -/
@[simp]
theorem beamSplitterBlock_apply (p : ℕ) (i j : Fin 2) :
    beamSplitterBlock p i j =
      if i = j then (Real.cos (2 * Real.pi / p) : ℂ)
      else Complex.I * (Real.sin (2 * Real.pi / p) : ℂ) :=
  rfl

/-- `beamSplitterBlock p` equals the `2 × 2` principal submatrix of `U_A(2π / p)` on `(0, p)`
for every odd prime `p`. -/
theorem beamSplitterBlock_eq_submatrix {p : ℕ} [NeZero (2 * p)] (hp : p.Prime) (hp2 : 2 < p) :
    beamSplitterBlock p =
      (hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
        (2 * Real.pi / p)).submatrix
        (fun i : Fin 2 ↦ if i = 0 then (0 : ZMod (2 * p)) else (p : ZMod (2 * p)))
        (fun j : Fin 2 ↦ if j = 0 then (0 : ZMod (2 * p)) else (p : ZMod (2 * p))) := by
  obtain ⟨h00, hpp, hp0, h0p⟩ := revival_amplitudes_two_mul_prime hp hp2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [beamSplitterBlock, h00, hpp, hp0, h0p]

/-- `beamSplitterBlock p` is unitary: `P * Pᴴ = 1` and `Pᴴ * P = 1`. -/
theorem beamSplitterBlock_unitary (p : ℕ) :
    beamSplitterBlock p * (beamSplitterBlock p)ᴴ = 1 ∧
      (beamSplitterBlock p)ᴴ * beamSplitterBlock p = 1 := by
  have htrig : (Real.cos (2 * Real.pi / p) : ℂ) ^ 2 + (Real.sin (2 * Real.pi / p) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (2 * Real.pi / p)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, beamSplitterBlock, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    · linear_combination htrig - (Real.sin (2 * Real.pi / p) : ℂ) ^ 2 * hI
    · ring
    · ring
    · linear_combination htrig - (Real.sin (2 * Real.pi / p) : ℂ) ^ 2 * hI
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, beamSplitterBlock, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    · linear_combination htrig - (Real.sin (2 * Real.pi / p) : ℂ) ^ 2 * hI
    · ring
    · ring
    · linear_combination htrig - (Real.sin (2 * Real.pi / p) : ℂ) ^ 2 * hI

/-- Transmissivity `T = cos^2(2π / p)` and reflectivity `R = sin^2(2π / p)` of `beamSplitterBlock p`
sum to `1`. -/
theorem beamSplitterBlock_transmissivity_add_reflectivity (p : ℕ) :
    ‖beamSplitterBlock p 0 0‖ ^ 2 + ‖beamSplitterBlock p 1 0‖ ^ 2 = 1 := by
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, beamSplitterBlock]

/-- Explicit `n = 6` (`p = 3`) revival example under adjacency and Laplacian Hamiltonians. -/
theorem revival_example_six :
    HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
      0 3 (2 * Real.pi / 3) ∧
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
      (2 * Real.pi / 3) 0 0 = (-1 / 2 : ℂ) ∧
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
      (2 * Real.pi / 3) 3 0 = Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) ∧
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).lapMatrix ℂ)
      (2 * Real.pi / 3) 0 0 = ((1 / 4 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 3 / 4 : ℝ) : ℂ) ∧
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).lapMatrix ℂ)
      (2 * Real.pi / 3) 3 0 = ((3 / 4 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 3 / 4 : ℝ) : ℂ) := by
  have hp : Nat.Prime 3 := by decide
  have hp2 : 2 < 3 := by decide
  have hrev : HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
      0 3 (2 * Real.pi / 3) := by
    simpa using exists_revival_two_mul_prime hp hp2
  obtain ⟨h00, _, hp0, _⟩ := revival_amplitudes_two_mul_prime hp hp2
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hA00 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
      (2 * Real.pi / 3) 0 0 = (-1 / 2 : ℂ) := by
    simpa [hcos] using h00
  have hA30 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
      (2 * Real.pi / 3) 3 0 = Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    simpa [hsin] using hp0
  obtain ⟨hL00, hL30⟩ := laplacian_revival_amplitudes (n := 6) (by decide) 0 3 (2 * Real.pi / 3)
  have htot6 : Nat.totient 6 = 2 := by decide
  have hexp6 : Complex.exp (-Complex.I * ((Nat.totient 6 : ℕ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
      ((-1 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [htot6]
    have harg : -Complex.I * ((2 : ℕ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ) =
        ((-4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hc4 : Real.cos (-4 * Real.pi / 3) = -1 / 2 := by
      rw [show (-4 * Real.pi / 3 : ℝ) = -Real.pi + -(Real.pi / 3) by ring, Real.cos_add]
      simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three,
        Real.sin_pi_div_three]
      ring
    have hs4 : Real.sin (-4 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (-4 * Real.pi / 3 : ℝ) = -Real.pi + -(Real.pi / 3) by ring, Real.sin_add]
      simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three,
        Real.sin_pi_div_three]
      ring
    rw [hc4, hs4]
    ring
  refine ⟨hrev, hA00, hA30, ?_, ?_⟩
  · rw [hL00, hexp6, hA00]
    simp
    ring
  · have hstar : star (Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) =
        -Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
      simp
    rw [hL30, hexp6, hA30, hstar]
    push_cast
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℂ) * hsq3 - ((Real.sqrt 3 : ℂ) ^ 2 / 4) * Complex.I_sq

/-- Explicit `n = 10` (`p = 5`) revival example with exact radical amplitudes
`α = (√5 - 1) / 4` and `β = i √(10 + 2 √5) / 4`. -/
theorem revival_example_ten :
    HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 10).adjMatrix ℂ)
      0 5 (2 * Real.pi / 5) ∧
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 10).adjMatrix ℂ)
      (2 * Real.pi / 5) 0 0 = (((Real.sqrt 5 - 1) / 4 : ℝ) : ℂ) ∧
    hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 10).adjMatrix ℂ)
      (2 * Real.pi / 5) 5 0 =
      Complex.I * ((Real.sqrt (10 + 2 * Real.sqrt 5) / 4 : ℝ) : ℂ) := by
  have hp : Nat.Prime 5 := by decide
  have hp2 : 2 < 5 := by decide
  have hrev : HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 10).adjMatrix ℂ)
      0 5 (2 * Real.pi / 5) := by
    simpa using exists_revival_two_mul_prime hp hp2
  obtain ⟨h00, _, hp0, _⟩ := revival_amplitudes_two_mul_prime hp hp2
  have hcos : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show (2 * Real.pi / 5 : ℝ) = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 8 : ℝ) * hsq
  have hsin : Real.sin (2 * Real.pi / 5) = Real.sqrt (10 + 2 * Real.sqrt 5) / 4 := by
    have hnonneg : 0 ≤ Real.sin (2 * Real.pi / 5) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    have hsq_sin : Real.sin (2 * Real.pi / 5) ^ 2 = (10 + 2 * Real.sqrt 5) / 16 := by
      have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi / 5)
      rw [hcos] at h1
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      linear_combination h1 - (1 / 16 : ℝ) * hsq5
    rw [← Real.sqrt_sq hnonneg, hsq_sin, Real.sqrt_div (by positivity),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hrev, by simpa [hcos] using h00, by simpa [hsin] using hp0⟩

end TwoMulPrimeRevival

end Papers.arxiv_2605_13645
