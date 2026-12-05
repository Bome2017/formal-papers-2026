module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "$\mathit{SB}(3,n)$ has no
   Hamiltonian cycle when $n$ is even: a sign-of-permutation proof, with extension to all odd
   $m\equiv 3\pmod 4$", arXiv:2605.09489, https://arxiv.org/abs/2605.09489. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09489.Digraph
public import Papers.arxiv_2605_09489.NecklaceParity
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SigmaCongr

/-!
# Sign Obstruction, Main Non-Hamiltonicity Theorem, and Scope Sharpness

This module formalizes Sections 4 and 5 of `ex224.tex`
(`arXiv:2605.09489`) under standard Lean axioms, completing the permutation-sign proof that
Knuth's shift-and-save-or-bump digraph $\mathit{SB}(m, n)$ has no directed Hamiltonian cycle
whenever $m \equiv 3 \pmod{4}$ and $n \ge 1$ is even:

1. **Fiber-orbit count and permutation sign of $A_b$**:
   Splitting `Fin n → Fin m` (`1 ≤ n`) into `(wordPrefix y, y (n - 1))` conjugates
   `fiberBumpPerm b` to a fiberwise product over `p : Fin (n - 1) → Fin m` of identity maps
   (when `b p = 0`, contributing $m$ orbits) and single $m$-cycles (when `b p = 1`, contributing
   $1$ orbit). Hence `orbitCount (fiberBumpPerm b)` yields
   $$\mathrm{sgn}(A_b) = ((-1)^{m - 1})^{|\{p : b(p) = 1\}|}$$
   for all $m \ge 1$ and $n \ge 1$. For odd $m$, $\mathrm{sgn}(A_b) = +1$ for every $b$, so
   $\mathrm{sgn}(f_S) = \mathrm{sgn}(\sigma)$.
2. **Orbit count and permutation sign of $\sigma$**:
   Identifying `SameCycle (shiftPerm m n)` with rotational equivalence on `Necklace (Fin m) n`
   gives `orbitCount (shiftPerm m n) = necklaceCount n m`, hence
   $\mathrm{sgn}(\sigma) = (-1)^{m^n - N(n, m)}$ and, for odd $m$,
   $\mathrm{sgn}(\sigma) = -(-1)^{N(n, m)}$.
3. **Main non-Hamiltonicity theorem and Ex. 224 resolution**:
   Any single $m^n$-cycle on $\Sigma_m^n$ with odd $m$ has sign $(-1)^{m^n - 1} = +1$. When
   $m \equiv 3 \pmod{4}$ and $n \ge 1$ is even, $N(n, m)$ is even so
   $\mathrm{sgn}(f_S) = \mathrm{sgn}(\sigma) = -1$, contradicting $\mathrm{sgn}(f_S) = +1$.
   Specializing to $m = 3$ settles Knuth's TAOCP Exercise 7.2.2.4–224.
4. **Scope sharpness and counterexample to the unrestricted Ex. 225 hint**:
   For $m \equiv 1 \pmod{4}$ and even $n \ge 1$, $N(n, m)$ is odd and
   $\mathrm{sgn}(f_S) = \mathrm{sgn}(\sigma) = +1$. For even $m \ge 2$, $\mathrm{sgn}(A_b)$
   varies as $(-1)^{|\{p : b(p) = 1\}|}$ and takes both signs $\pm 1$. Moreover,
   $\mathit{SB}(7, 4)$ has no directed Hamiltonian cycle, refuting the literal claim
   $\forall m > 3,\; n > 2,\; \mathit{SB}(m, n)$ is Hamiltonian.
5. **Intended-domain benchmarks**:
   Joint verification on $(m, n) \in \{(3, 4), (3, 6), (7, 4)\}$ together with positive
   Hamiltonicity witnesses at $(3, 3)$ (odd $n$) and $(2, 2)$ (even $m$).

## Main declarations

* `Papers.«arxiv-2605.09489».sign_fiberBumpPerm_of_odd`,
  `Papers.«arxiv-2605.09489».sign_feedbackPerm_eq_sign_shiftPerm`,
  `Papers.«arxiv-2605.09489».sign_choicePerm_eq_sign_shiftPerm`
* `Papers.«arxiv-2605.09489».sameCycle_shiftPerm_iff`,
  `Papers.«arxiv-2605.09489».orbitCount_shiftPerm`,
  `Papers.«arxiv-2605.09489».sign_shiftPerm_eq_neg_one_pow`,
  `Papers.«arxiv-2605.09489».sign_shiftPerm_of_odd`,
  `Papers.«arxiv-2605.09489».sign_shiftPerm_eq_neg_one_iff_even_necklaceCount`,
  `Papers.«arxiv-2605.09489».sign_shiftPerm_eq_one_iff_odd_necklaceCount`
* `Papers.«arxiv-2605.09489».sign_of_isCycleOn_univ`,
  `Papers.«arxiv-2605.09489».sign_eq_one_of_isCycleOn_univ_odd`
* `Papers.«arxiv-2605.09489».not_isCycleOn_univ_feedbackPerm`,
  `Papers.«arxiv-2605.09489».not_isCycleOn_univ_choicePerm`,
  `Papers.«arxiv-2605.09489».not_hasDirectedHamiltonCycle_sbDigraph`,
  `Papers.«arxiv-2605.09489».not_hasDirectedHamiltonCycle_sbDigraph_of_modEq`,
  `Papers.«arxiv-2605.09489».not_exists_arrowWalk_hamiltonian_sbDigraph`,
  `Papers.«arxiv-2605.09489».not_hasDirectedHamiltonCycle_sbDigraph_three`
* `Papers.«arxiv-2605.09489».sign_shiftPerm_eq_one_of_mod_four_eq_one`,
  `Papers.«arxiv-2605.09489».sign_feedbackPerm_eq_one_of_mod_four_eq_one`,
  `Papers.«arxiv-2605.09489».sign_fiberBumpPerm_of_even`,
  `Papers.«arxiv-2605.09489».sign_fiberBumpPerm_choiceFeedback_of_even`,
  `Papers.«arxiv-2605.09489».exists_sign_fiberBumpPerm_ne_of_even`,
  `Papers.«arxiv-2605.09489».not_hasDirectedHamiltonCycle_sbDigraph_seven_four`,
  `Papers.«arxiv-2605.09489».not_forall_gt_three_gt_two_hasDirectedHamiltonCycle`
* `Papers.«arxiv-2605.09489».hasDirectedHamiltonCycle_sbDigraph_two_two`,
  `Papers.«arxiv-2605.09489».sbDigraph_intended_domain_benchmarks`

## Source correspondence

Corresponds to Sections 4 and 5 of `ex224.tex`
(`arXiv:2605.09489`):
* Section 4, Lemma 7 (`\label{lem:signA}`, lines 259–272): `sign_fiberBumpPerm_of_odd`.
* Section 4, Corollary 8 (`\label{cor:signfS}`, lines 274–276):
  `sign_feedbackPerm_eq_sign_shiftPerm`, `sign_choicePerm_eq_sign_shiftPerm`.
* Section 4, Eq. (2) (`\label{eq:sigmasign}`, lines 296–300):
  `sameCycle_shiftPerm_iff`, `orbitCount_shiftPerm`, `sign_shiftPerm_eq_neg_one_pow`.
* Section 4, Eq. (3) (`\label{eq:signsigma-odd}`, lines 301–305):
  `sign_shiftPerm_of_odd`, `sign_shiftPerm_eq_neg_one_iff_even_necklaceCount`,
  `sign_shiftPerm_eq_one_iff_odd_necklaceCount`.
* Section 5, Theorem 12 (`\label{thm:main}`, lines 407–422):
  `sign_of_isCycleOn_univ`, `sign_eq_one_of_isCycleOn_univ_odd`,
  `not_isCycleOn_univ_feedbackPerm`, `not_isCycleOn_univ_choicePerm`,
  `not_hasDirectedHamiltonCycle_sbDigraph`, `not_hasDirectedHamiltonCycle_sbDigraph_of_modEq`,
  `not_exists_arrowWalk_hamiltonian_sbDigraph`.
* Section 5, Corollary 13 (`\label{cor:ex224}`, lines 424–426):
  `not_hasDirectedHamiltonCycle_sbDigraph_three`.
* Section 5, Remark 16 (`\label{rem:scope}`, lines 453–473):
  `sign_shiftPerm_eq_one_of_mod_four_eq_one`, `sign_feedbackPerm_eq_one_of_mod_four_eq_one`,
  `sign_fiberBumpPerm_of_even`, `sign_fiberBumpPerm_choiceFeedback_of_even`,
  `exists_sign_fiberBumpPerm_ne_of_even`, `not_hasDirectedHamiltonCycle_sbDigraph_seven_four`,
  `not_forall_gt_three_gt_two_hasDirectedHamiltonCycle`.
-/

@[expose] public section

namespace Papers.arxiv_2605_09489

open Finset

/-! ### Section 4: Fiber-Orbit Sign of $A_b$ and Permutation Sign of $\sigma$ -/

section FiberBumpSign

private def prefixLastEquiv (m n : ℕ) (hn : 1 ≤ n) :
    (Fin n → Fin m) ≃ Σ _ : Fin (n - 1) → Fin m, Fin m where
  toFun y := ⟨wordPrefix y, y ⟨n - 1, by omega⟩⟩
  invFun pc i := if _ : i.1 = n - 1 then pc.2 else pc.1 ⟨i.1, by have := i.2; omega⟩
  left_inv y := by
    funext i
    dsimp only
    split_ifs with hi
    · exact congrArg y (Fin.ext hi.symm)
    · rw [wordPrefix_apply]
  right_inv := by
    rintro ⟨p, c⟩
    apply Sigma.ext
    · funext j
      have hj := j.2
      have hne : (⟨j.1, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
      dsimp only
      rw [wordPrefix_apply, dite_eq_right hne]
    · simp

private def modSuccPerm (m : ℕ) : Equiv.Perm (Fin m) where
  toFun c := ⟨(c.1 + 1) % m, Nat.mod_lt _ c.pos⟩
  invFun c := ⟨(c.1 + m - 1) % m, Nat.mod_lt _ c.pos⟩
  left_inv c := by
    apply Fin.ext
    have hm : 0 < m := c.pos
    dsimp only
    by_cases h : c.1 + 1 < m
    · rw [Nat.mod_eq_of_lt h, show c.1 + 1 + m - 1 = c.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
    · rw [show c.1 + 1 = m by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      omega
  right_inv c := by
    apply Fin.ext
    have hm : 0 < m := c.pos
    dsimp only
    rcases c with ⟨_ | c', hc⟩
    · rw [zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega,
        Nat.mod_self]
    · rw [show c' + 1 + m - 1 = c' + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : c' < m), Nat.mod_eq_of_lt hc]

private lemma modSuccPerm_pow_apply_val (m k : ℕ) (c : Fin m) :
    (((modSuccPerm m) ^ k) c).1 = (c.1 + k) % m := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt c.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((((modSuccPerm m) ^ k) c).1 + 1) % m = (c.1 + (k + 1)) % m
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

private lemma orbitCount_modSuccPerm {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.orbitCount (modSuccPerm m) = 1 := by
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine TauCeti.orbitCount_eq_one_of_forall_sameCycle fun a b ↦ ?_
  have h0 : ∀ x : Fin m, (modSuccPerm m).SameCycle ⟨0, hm⟩ x := fun x ↦ by
    refine ⟨(x.1 : ℤ), ?_⟩
    rw [zpow_natCast]
    apply Fin.ext
    rw [modSuccPerm_pow_apply_val, zero_add, Nat.mod_eq_of_lt x.2]
  exact (h0 a).symm.trans (h0 b)

private lemma permCongr_prefixLastEquiv_fiberBumpPerm {m n : ℕ} (hn : 1 ≤ n)
    (b : (Fin (n - 1) → Fin m) → Fin 2) :
    (prefixLastEquiv m n hn).permCongr (fiberBumpPerm b) =
      Equiv.Perm.sigmaCongrRight fun p ↦
        if b p = 0 then (1 : Equiv.Perm (Fin m)) else modSuccPerm m := by
  apply Equiv.Perm.ext
  rintro ⟨p, c⟩
  have hinv := (prefixLastEquiv m n hn).apply_symm_apply ⟨p, c⟩
  have hpref : wordPrefix ((prefixLastEquiv m n hn).symm ⟨p, c⟩) = p :=
    congrArg Sigma.fst hinv
  have hlast : ((prefixLastEquiv m n hn).symm ⟨p, c⟩) ⟨n - 1, by omega⟩ = c := by
    have hp : (prefixLastEquiv m n hn ((prefixLastEquiv m n hn).symm ⟨p, c⟩)).2 = c := by
      rw [hinv]
    exact hp
  apply Sigma.ext
  · change wordPrefix (fiberBumpPerm b ((prefixLastEquiv m n hn).symm ⟨p, c⟩)) = p
    rw [wordPrefix_fiberBumpPerm, hpref]
  · rw [heq_iff_eq]
    apply Fin.ext
    change (fiberBumpPerm b ((prefixLastEquiv m n hn).symm ⟨p, c⟩) ⟨n - 1, by omega⟩).1 =
      ((if b p = 0 then (1 : Equiv.Perm (Fin m)) else modSuccPerm m) c).1
    rw [fiberBumpPerm_apply, ite_eq_left (rfl : (⟨n - 1, _⟩ : Fin n).1 = n - 1), hpref, hlast]
    split_ifs with hb0
    · rw [hb0, Fin.val_zero, add_zero]
      dsimp only
      rw [Nat.mod_eq_of_lt c.2]
      rfl
    · have hb1 : (b p).1 = 1 := by
        have hlt := (b p).2
        have hne : (b p).1 ≠ 0 := fun h ↦ hb0 (Fin.ext h)
        omega
      rw [hb1]
      rfl

private lemma orbitCount_fiberBumpPerm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (b : (Fin (n - 1) → Fin m) → Fin 2) :
    TauCeti.orbitCount (fiberBumpPerm b) =
      #{p : Fin (n - 1) → Fin m | b p = 0} * m +
        #{p : Fin (n - 1) → Fin m | b p = 1} := by
  have heq : TauCeti.orbitCount (fiberBumpPerm b) =
      TauCeti.orbitCount ((prefixLastEquiv m n hn).permCongr (fiberBumpPerm b)) :=
    (Equiv.orbitCount_permCongr (prefixLastEquiv m n hn) (fiberBumpPerm b)).symm
  rw [heq, permCongr_prefixLastEquiv_fiberBumpPerm hn b, Equiv.Perm.orbitCount_sigmaCongrRight]
  have hfib : ∀ p : Fin (n - 1) → Fin m,
      TauCeti.orbitCount (if b p = 0 then (1 : Equiv.Perm (Fin m)) else modSuccPerm m) =
        if b p = 0 then m else 1 := fun p ↦ by
    split_ifs with hb0
    · rw [TauCeti.orbitCount_one, Nat.card_fin]
    · exact orbitCount_modSuccPerm hm
  simp_rw [hfib, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one]
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt := (b p).2
  constructor
  · intro hne
    exact Fin.ext (by have h0 : (b p).1 ≠ 0 := fun h ↦ hne (Fin.ext h); omega)
  · intro h1 h0
    rw [h1] at h0
    exact absurd (congrArg Fin.val h0) (by decide)

private lemma sign_fiberBumpPerm_eq_neg_one_pow {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (b : (Fin (n - 1) → Fin m) → Fin 2) :
    Equiv.Perm.sign (fiberBumpPerm b) =
      ((-1 : ℤˣ) ^ (m - 1)) ^ #{p : Fin (n - 1) → Fin m | b p = 1} := by
  classical
  let S₀ := Finset.univ.filter (fun p : Fin (n - 1) → Fin m ↦ b p = 0)
  let S₁ := Finset.univ.filter (fun p : Fin (n - 1) → Fin m ↦ b p = 1)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp0 hp1
    rw [hp0] at hp1
    exact absurd (congrArg Fin.val hp1) (by decide)
  have huniv : S₀ ∪ S₁ = Finset.univ := by
    ext p
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hlt := (b p).2
    rcases Nat.eq_zero_or_pos (b p).1 with h0 | hpos
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by omega))
  have hsum_card : #S₀ + #S₁ = m ^ (n - 1) := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hpow : m ^ n = m ^ (n - 1) * m := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  have hcard : Fintype.card (Fin n → Fin m) = #S₀ * m + #S₁ * m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hpow, ← hsum_card, add_mul]
  have hsub :
      Fintype.card (Fin n → Fin m) - TauCeti.orbitCount (fiberBumpPerm b) = #S₁ * (m - 1) := by
    rw [orbitCount_fiberBumpPerm hm hn b, hcard]
    change #S₀ * m + #S₁ * m - (#S₀ * m + #S₁) = #S₁ * (m - 1)
    have h1 : #S₁ * (m - 1) + #S₁ = #S₁ * m := by
      have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
      rw [← mul_add_one, hm1]
    omega
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, hsub, mul_comm, pow_mul]

/-- **Sign of the fiber bump permutation for odd $m$**: for odd $m$ and any binary feedback
function $b : \Sigma_m^{n - 1} \to \{0, 1\}$, `fiberBumpPerm b` is an even permutation
($\mathrm{sgn}(A_b) = +1$). -/
theorem sign_fiberBumpPerm_of_odd {m n : ℕ} (hm : Odd m)
    (b : (Fin (n - 1) → Fin m) → Fin 2) :
    Equiv.Perm.sign (fiberBumpPerm b) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Fin 0 → Fin m) := inferInstance
    rw [Subsingleton.elim (fiberBumpPerm b) 1, map_one]
  · have hm1 : 1 ≤ m := hm.pos
    rw [sign_fiberBumpPerm_eq_neg_one_pow hm1 hn b]
    obtain ⟨k, rfl⟩ := hm
    have hev : (2 * k + 1 - 1) = 2 * k := by omega
    rw [hev, pow_mul, neg_one_sq, one_pow, one_pow]

/-- **Sign equality for feedback permutations**: for odd $m$ and any binary feedback function
$b : \Sigma_m^{n - 1} \to \{0, 1\}$, `feedbackPerm b` has the same permutation sign as
`shiftPerm m n`. -/
theorem sign_feedbackPerm_eq_sign_shiftPerm {m n : ℕ} (hm : Odd m)
    (b : (Fin (n - 1) → Fin m) → Fin 2) :
    Equiv.Perm.sign (feedbackPerm b) = Equiv.Perm.sign (shiftPerm m n) := by
  rw [feedbackPerm_eq_fiberBumpPerm_mul_shiftPerm, map_mul, sign_fiberBumpPerm_of_odd hm b,
    one_mul]

/-- **Sign equality for choice-set permutations**: for odd $m$ and any choice set
$S \subseteq \Sigma_m^{n - 1}$, `choicePerm S` has the same permutation sign as
`shiftPerm m n`. -/
theorem sign_choicePerm_eq_sign_shiftPerm {m n : ℕ} (hm : Odd m)
    (S : Finset (Fin (n - 1) → Fin m)) :
    Equiv.Perm.sign (choicePerm S) = Equiv.Perm.sign (shiftPerm m n) := by
  rw [choicePerm_def, sign_feedbackPerm_eq_sign_shiftPerm hm]

end FiberBumpSign

section ShiftSign

private lemma shiftPerm_inv_pow_apply {m n : ℕ} (k : ℕ) (u : Fin n → Fin m) :
    (((shiftPerm m n)⁻¹ ^ k) u) = wordRotate n k u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, show (shiftPerm m n)⁻¹ = (shiftPerm m n).symm from rfl,
      shiftPerm_symm_apply, ← wordRotate_add, Nat.add_comm 1 k]

/-- Two words `u, v : Fin n → Fin m` lie in the same cycle of `shiftPerm m n` if and only if
they represent the same necklace in `Necklace (Fin m) n`. -/
theorem sameCycle_shiftPerm_iff {m n : ℕ} (u v : Fin n → Fin m) :
    (shiftPerm m n).SameCycle u v ↔ Necklace.mk u = Necklace.mk v := by
  rw [← Equiv.Perm.sameCycle_inv, Necklace.mk_eq_mk_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by rwa [← shiftPerm_inv_pow_apply]⟩
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast, shiftPerm_inv_pow_apply, hk]

/-- The number of orbits of `shiftPerm m n` on `Fin n → Fin m` equals the necklace count
`necklaceCount n m`. -/
theorem orbitCount_shiftPerm (m n : ℕ) :
    TauCeti.orbitCount (shiftPerm m n) = necklaceCount n m := by
  rw [TauCeti.orbitCount_def, necklaceCount_def, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Quotient.congrRight fun u v ↦ ?_)
  exact (sameCycle_shiftPerm_iff u v).trans Necklace.mk_eq_mk_iff

/-- Exact sign formula for the cyclic shift `shiftPerm m n`:
`Equiv.Perm.sign (shiftPerm m n) = (-1 : ℤˣ) ^ (m ^ n - necklaceCount n m)`. -/
theorem sign_shiftPerm_eq_neg_one_pow (m n : ℕ) :
    Equiv.Perm.sign (shiftPerm m n) = (-1 : ℤˣ) ^ (m ^ n - necklaceCount n m) := by
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, orbitCount_shiftPerm, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- Sign formula for `shiftPerm m n` when `m` is odd:
`Equiv.Perm.sign (shiftPerm m n) = -((-1 : ℤˣ) ^ necklaceCount n m)`. -/
theorem sign_shiftPerm_of_odd {m n : ℕ} (hm : Odd m) :
    Equiv.Perm.sign (shiftPerm m n) = -((-1 : ℤˣ) ^ necklaceCount n m) := by
  have hle : necklaceCount n m ≤ m ^ n := by
    rw [← orbitCount_shiftPerm]
    exact (shiftPerm m n).orbitCount_le_card.trans_eq (by simp)
  have hpow_odd : Odd (m ^ n) := hm.pow
  rw [sign_shiftPerm_eq_neg_one_pow]
  rcases Nat.even_or_odd (necklaceCount n m) with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨k, hk⟩ := hpow_odd
    have hdiff_odd : Odd (m ^ n - necklaceCount n m) := ⟨k - r, by omega⟩
    have h1 : (-1 : ℤˣ) ^ (m ^ n - necklaceCount n m) = -1 := hdiff_odd.neg_one_pow
    have h2 : (-1 : ℤˣ) ^ necklaceCount n m = 1 := by
      rw [hr, show r + r = 2 * r by omega, pow_mul, neg_one_sq, one_pow]
    rw [h1, h2]
  · obtain ⟨k, hk⟩ := hpow_odd
    have hdiff_even : Even (m ^ n - necklaceCount n m) := ⟨k - r, by omega⟩
    have h1 : (-1 : ℤˣ) ^ (m ^ n - necklaceCount n m) = 1 := hdiff_even.neg_one_pow
    have h2 : (-1 : ℤˣ) ^ necklaceCount n m = -1 := by
      rw [hr, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [h1, h2, neg_neg]

/-- For odd $m$, `shiftPerm m n` is an odd permutation ($\mathrm{sgn}(\sigma) = -1$) if and only
if `necklaceCount n m` is even. -/
theorem sign_shiftPerm_eq_neg_one_iff_even_necklaceCount {m n : ℕ} (hm : Odd m) :
    Equiv.Perm.sign (shiftPerm m n) = -1 ↔ Even (necklaceCount n m) := by
  rw [sign_shiftPerm_of_odd hm]
  rcases Nat.even_or_odd (necklaceCount n m) with h | h
  · exact iff_of_true (by simp [h.neg_one_pow]) h
  · exact iff_of_false (by simp [h.neg_one_pow, (by decide : (1 : ℤˣ) ≠ -1)])
      (Nat.not_even_iff_odd.mpr h)

/-- For odd $m$, `shiftPerm m n` is an even permutation ($\mathrm{sgn}(\sigma) = +1$) if and only
if `necklaceCount n m` is odd. -/
theorem sign_shiftPerm_eq_one_iff_odd_necklaceCount {m n : ℕ} (hm : Odd m) :
    Equiv.Perm.sign (shiftPerm m n) = 1 ↔ Odd (necklaceCount n m) := by
  rw [sign_shiftPerm_of_odd hm]
  rcases Nat.even_or_odd (necklaceCount n m) with h | h
  · exact iff_of_false (by simp [h.neg_one_pow, (by decide : (-1 : ℤˣ) ≠ 1)])
      (Nat.not_odd_iff_even.mpr h)
  · exact iff_of_true (by simp [h.neg_one_pow]) h

end ShiftSign

/-! ### Section 5: Main Non-Hamiltonicity Theorem, Ex. 224 Resolution, and Scope Sharpness -/

section MainTheorem

/-- Any permutation `π` of a nonempty finite type `α` that forms a single cycle on `Set.univ`
has sign `(-1 : ℤˣ) ^ (Fintype.card α - 1)`. -/
theorem sign_of_isCycleOn_univ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {π : Equiv.Perm α} (hπ : π.IsCycleOn Set.univ) :
    Equiv.Perm.sign π = (-1 : ℤˣ) ^ (Fintype.card α - 1) := by
  have horb : TauCeti.orbitCount π = 1 :=
    TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦
      hπ.2 (Set.mem_univ x) (Set.mem_univ y)
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, horb]

/-- Any single-cycle permutation on `Fin n → Fin m` with odd `m` has sign `+1`. -/
theorem sign_eq_one_of_isCycleOn_univ_odd {m n : ℕ} (hm : Odd m)
    {π : Equiv.Perm (Fin n → Fin m)} (hπ : π.IsCycleOn Set.univ) :
    Equiv.Perm.sign π = 1 := by
  have hne : Nonempty (Fin n → Fin m) := ⟨fun _ ↦ ⟨0, hm.pos⟩⟩
  rw [sign_of_isCycleOn_univ hπ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨k, hk⟩ := hm.pow (n := n)
  have hev : Even (m ^ n - 1) := ⟨k, by omega⟩
  exact hev.neg_one_pow

/-- Whenever `m % 4 = 3`, `1 ≤ n`, and `n` is even, no binary feedback permutation
`feedbackPerm b` on `Fin n → Fin m` can form a single cycle on `Set.univ`. -/
theorem not_isCycleOn_univ_feedbackPerm {m n : ℕ} (hm : m % 4 = 3) (hn : 1 ≤ n) (heven : Even n)
    (b : (Fin (n - 1) → Fin m) → Fin 2) :
    ¬ (feedbackPerm b).IsCycleOn Set.univ := by
  intro hcyc
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have hsign1 : Equiv.Perm.sign (feedbackPerm b) = 1 :=
    sign_eq_one_of_isCycleOn_univ_odd hodd hcyc
  have hsign_neg : Equiv.Perm.sign (feedbackPerm b) = -1 := by
    rw [sign_feedbackPerm_eq_sign_shiftPerm hodd b,
      sign_shiftPerm_eq_neg_one_iff_even_necklaceCount hodd]
    exact even_necklaceCount_of_mod_four_eq_three hm hn heven
  exact (by decide : (1 : ℤˣ) ≠ -1) (hsign1.symm.trans hsign_neg)

/-- Whenever `m % 4 = 3`, `1 ≤ n`, and `n` is even, no choice-set successor permutation
`choicePerm S` on `Fin n → Fin m` can form a single cycle on `Set.univ`. -/
theorem not_isCycleOn_univ_choicePerm {m n : ℕ} (hm : m % 4 = 3) (hn : 1 ≤ n) (heven : Even n)
    (S : Finset (Fin (n - 1) → Fin m)) :
    ¬ (choicePerm S).IsCycleOn Set.univ := by
  rw [choicePerm_def]
  exact not_isCycleOn_univ_feedbackPerm hm hn heven (choiceFeedback S)

/-- **Main non-Hamiltonicity theorem**: if $m \equiv 3 \pmod{4}$ and $n \ge 1$ is even, then
$\mathit{SB}(m, n)$ has no directed Hamiltonian cycle. -/
theorem not_hasDirectedHamiltonCycle_sbDigraph {m n : ℕ} (hm : m % 4 = 3) (hn : 1 ≤ n)
    (heven : Even n) :
    ¬ (sbDigraph m n).HasDirectedHamiltonCycle := by
  rw [hasDirectedHamiltonCycle_sbDigraph_iff_exists_feedbackPerm (by omega) hn]
  rintro ⟨b, hb⟩
  exact not_isCycleOn_univ_feedbackPerm hm hn heven b hb

/-- `Nat.ModEq` phrasing of `not_hasDirectedHamiltonCycle_sbDigraph`: if $m \equiv 3 \pmod{4}$
and $n \ge 1$ is even, then $\mathit{SB}(m, n)$ has no directed Hamiltonian cycle. -/
theorem not_hasDirectedHamiltonCycle_sbDigraph_of_modEq {m n : ℕ} (hm : m ≡ 3 [MOD 4])
    (hn : 1 ≤ n) (heven : Even n) :
    ¬ (sbDigraph m n).HasDirectedHamiltonCycle :=
  not_hasDirectedHamiltonCycle_sbDigraph (by simpa [Nat.ModEq] using hm) hn heven

/-- `TauCeti.ArrowWalk` phrasing of the main theorem: if $m \equiv 3 \pmod{4}$ and $n \ge 1$ is
even, then `sbDigraph m n` admits no closed `ArrowWalk` cycle of length $m^n$. -/
theorem not_exists_arrowWalk_hamiltonian_sbDigraph {m n : ℕ} (hm : m % 4 = 3) (hn : 1 ≤ n)
    (heven : Even n) :
    ¬ ∃ (v : Fin n → Fin m) (c : TauCeti.ArrowWalk (sbDigraph m n).AdjHom v v),
      c.IsCycle ∧ c.length = m ^ n := by
  rw [← hasDirectedHamiltonCycle_sbDigraph_iff_exists_arrowWalk_isCycle (by omega)]
  exact not_hasDirectedHamiltonCycle_sbDigraph hm hn heven

/-- **Resolution of Knuth's TAOCP Exercise 7.2.2.4–224**: $\mathit{SB}(3, n)$ has no directed
Hamiltonian cycle when $n \ge 1$ is even. -/
theorem not_hasDirectedHamiltonCycle_sbDigraph_three {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    ¬ (sbDigraph 3 n).HasDirectedHamiltonCycle :=
  not_hasDirectedHamiltonCycle_sbDigraph (by decide) hn heven

end MainTheorem

section ScopeAndBenchmarks

/-- In the complementary odd residue class $m \equiv 1 \pmod{4}$ with positive even $n$,
`shiftPerm m n` is an even permutation ($\mathrm{sgn}(\sigma) = +1$). -/
theorem sign_shiftPerm_eq_one_of_mod_four_eq_one {m n : ℕ} (hm : m % 4 = 1) (hn : 1 ≤ n)
    (heven : Even n) :
    Equiv.Perm.sign (shiftPerm m n) = 1 := by
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  exact (sign_shiftPerm_eq_one_iff_odd_necklaceCount hodd).mpr
    (odd_necklaceCount_of_mod_four_eq_one hm hn heven)

/-- For $m \equiv 1 \pmod{4}$ and positive even $n$, every feedback permutation `feedbackPerm b`
has sign $+1$, matching the sign of a single $m^n$-cycle so no sign contradiction arises. -/
theorem sign_feedbackPerm_eq_one_of_mod_four_eq_one {m n : ℕ} (hm : m % 4 = 1) (hn : 1 ≤ n)
    (heven : Even n) (b : (Fin (n - 1) → Fin m) → Fin 2) :
    Equiv.Perm.sign (feedbackPerm b) = 1 := by
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  rw [sign_feedbackPerm_eq_sign_shiftPerm hodd b,
    sign_shiftPerm_eq_one_of_mod_four_eq_one hm hn heven]

/-- For even $m \ge 2$ and $n \ge 1$, the fiber bump permutation `fiberBumpPerm b` has sign
`(-1 : ℤˣ) ^ #{p : Fin (n - 1) → Fin m | b p = 1}`. -/
theorem sign_fiberBumpPerm_of_even {m n : ℕ} (heven : Even m) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (b : (Fin (n - 1) → Fin m) → Fin 2) :
    Equiv.Perm.sign (fiberBumpPerm b) =
      (-1 : ℤˣ) ^ #{p : Fin (n - 1) → Fin m | b p = 1} := by
  rw [sign_fiberBumpPerm_eq_neg_one_pow (by omega) hn b]
  obtain ⟨k, rfl⟩ := heven
  have hodd : Odd (k + k - 1) := ⟨k - 1, by omega⟩
  rw [hodd.neg_one_pow]

/-- For even $m \ge 2$ and $n \ge 2$, the fiber bump permutation associated to a choice set
`S : Finset (Fin (n - 1) → Fin m)` has sign `(-1 : ℤˣ) ^ #S`. -/
theorem sign_fiberBumpPerm_choiceFeedback_of_even {m n : ℕ} (heven : Even m) (hm : 2 ≤ m)
    (hn : 2 ≤ n) (S : Finset (Fin (n - 1) → Fin m)) :
    Equiv.Perm.sign (fiberBumpPerm (choiceFeedback S)) = (-1 : ℤˣ) ^ #S := by
  classical
  rw [sign_fiberBumpPerm_of_even heven hm (by omega) (choiceFeedback S)]
  have hfilt :
      Finset.univ.filter (fun p : Fin (n - 1) → Fin m ↦ choiceFeedback S p = 1) =
        Finset.univ \ S := by
    ext p
    simp only [Finset.mem_univ, true_and, Finset.mem_sdiff, choiceFeedback_apply]
    by_cases hp : p ∈ S <;> simp [hp]
  rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hle : #S ≤ m ^ (n - 1) := by
    simpa [Fintype.card_fun] using Finset.card_le_univ S
  have hev_pow : Even (m ^ (n - 1)) := heven.pow_of_ne_zero (by omega)
  rcases Nat.even_or_odd (#S) with hS | hS <;> obtain ⟨t, ht⟩ := hev_pow
  · have hS_pow : (-1 : ℤˣ) ^ #S = 1 := hS.neg_one_pow
    obtain ⟨r, hr⟩ := hS
    have hdiff : Even (m ^ (n - 1) - #S) := ⟨t - r, by omega⟩
    rw [hdiff.neg_one_pow, hS_pow]
  · have hS_pow : (-1 : ℤˣ) ^ #S = -1 := hS.neg_one_pow
    obtain ⟨r, hr⟩ := hS
    have hdiff : Odd (m ^ (n - 1) - #S) := ⟨t - r - 1, by omega⟩
    rw [hdiff.neg_one_pow, hS_pow]

/-- For even $m \ge 2$ and $n \ge 1$, the sign of `fiberBumpPerm b` is not constant in `b`,
taking both values $+1$ and $-1$. -/
theorem exists_sign_fiberBumpPerm_ne_of_even {m n : ℕ} (heven : Even m) (hm : 2 ≤ m)
    (hn : 1 ≤ n) :
    ∃ b₁ b₂ : (Fin (n - 1) → Fin m) → Fin 2,
      Equiv.Perm.sign (fiberBumpPerm b₁) ≠ Equiv.Perm.sign (fiberBumpPerm b₂) := by
  classical
  let p₀ : Fin (n - 1) → Fin m := fun _ ↦ ⟨0, by omega⟩
  let b₁ : (Fin (n - 1) → Fin m) → Fin 2 := fun _ ↦ 0
  let b₂ : (Fin (n - 1) → Fin m) → Fin 2 := fun p ↦ if p = p₀ then 1 else 0
  refine ⟨b₁, b₂, ?_⟩
  have h1 : Equiv.Perm.sign (fiberBumpPerm b₁) = 1 := by
    rw [sign_fiberBumpPerm_of_even heven hm hn b₁]
    have hfilt : Finset.univ.filter (fun p : Fin (n - 1) → Fin m ↦ b₁ p = 1) = ∅ := by
      ext p; simp [b₁]
    rw [hfilt, Finset.card_empty, pow_zero]
  have h2 : Equiv.Perm.sign (fiberBumpPerm b₂) = -1 := by
    rw [sign_fiberBumpPerm_of_even heven hm hn b₂]
    have hfilt : Finset.univ.filter (fun p : Fin (n - 1) → Fin m ↦ b₂ p = 1) = {p₀} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, b₂]
      split_ifs with hp
      · simp [hp]
      · simp [hp, (by decide : (0 : Fin 2) ≠ 1)]
    rw [hfilt, Finset.card_singleton, pow_one]
  rw [h1, h2]
  decide

/-- The smallest case of the main theorem with $m > 3$ and $n > 2$: $\mathit{SB}(7, 4)$ has no
directed Hamiltonian cycle. -/
theorem not_hasDirectedHamiltonCycle_sbDigraph_seven_four :
    ¬ (sbDigraph 7 4).HasDirectedHamiltonCycle :=
  not_hasDirectedHamiltonCycle_sbDigraph (by decide) (by decide) (by decide)

/-- Counterexample to the unrestricted literal reading of Knuth's Ex. 225 hint ("$\mathit{SB}(m,
n)$ admits a Hamiltonian cycle for all $m > 3$ and $n > 2$"). -/
theorem not_forall_gt_three_gt_two_hasDirectedHamiltonCycle :
    ¬ ∀ m n : ℕ, 3 < m → 2 < n → (sbDigraph m n).HasDirectedHamiltonCycle := by
  intro h
  exact not_hasDirectedHamiltonCycle_sbDigraph_seven_four (h 7 4 (by decide) (by decide))

/-- Hypothesis-sharpness witness for even $m$: $\mathit{SB}(2, 2)$ admits the directed
Hamiltonian $4$-cycle $(0, 0) \to (0, 1) \to (1, 1) \to (1, 0) \to (0, 0)$, showing that the
odd-$m$ / $m \equiv 3 \pmod{4}$ hypothesis cannot be dropped. -/
theorem hasDirectedHamiltonCycle_sbDigraph_two_two :
    (sbDigraph 2 2).HasDirectedHamiltonCycle := by
  let C : List (Fin 2 → Fin 2) := [![0, 0], ![0, 1], ![1, 1], ![1, 0]]
  have hbump : ∀ x y : Fin 2 → Fin 2, bumpWord x = y → (sbDigraph 2 2).Adj x y := fun x y h ↦
    (sbDigraph_adj_of_one_le (by decide)).mpr (Or.inr h.symm)
  have hC : (sbDigraph 2 2).IsDirectedCycle C := by
    refine ⟨List.cons_ne_nil _ _, by decide, ?_, ?_⟩
    · simp only [C, List.isChain_cons_cons, List.isChain_singleton, and_true]
      refine ⟨hbump _ _ ?_, hbump _ _ ?_, hbump _ _ ?_⟩ <;>
        · funext i; fin_cases i <;> decide
    · exact hbump _ _ (by funext i; fin_cases i <;> decide)
  exact hC.hasDirectedHamiltonCycle_of_length_eq_card (by simp [C])

/-- Joint intended-domain benchmark theorem verifying vertex cardinalities, out-degree `2`,
non-Hamiltonicity on non-degenerate obstructed instances $(3, 4)$, $(3, 6)$, and $(7, 4)$, and
hypothesis-sharpness witnesses at $(3, 3)$ (odd $n$) and $(2, 2)$ (even $m$). -/
theorem sbDigraph_intended_domain_benchmarks :
    Fintype.card (Fin 4 → Fin 3) = 81 ∧
      Fintype.card (Fin 6 → Fin 3) = 729 ∧
      Fintype.card (Fin 4 → Fin 7) = 2401 ∧
      (∀ x : Fin 4 → Fin 3, (sbDigraph 3 4).outDegree x = 2) ∧
      ¬ (sbDigraph 3 4).HasDirectedHamiltonCycle ∧
      ¬ (sbDigraph 3 6).HasDirectedHamiltonCycle ∧
      ¬ (sbDigraph 7 4).HasDirectedHamiltonCycle ∧
      (sbDigraph 3 3).HasDirectedHamiltonCycle ∧
      (sbDigraph 2 2).HasDirectedHamiltonCycle :=
  ⟨by simp, by simp, by simp, fun x ↦ outDegree_sbDigraph (by decide) (by decide) x,
    not_hasDirectedHamiltonCycle_sbDigraph_three (by decide) (by decide),
    not_hasDirectedHamiltonCycle_sbDigraph_three (by decide) (by decide),
    not_hasDirectedHamiltonCycle_sbDigraph_seven_four,
    hasDirectedHamiltonCycle_sbDigraph_three_three,
    hasDirectedHamiltonCycle_sbDigraph_two_two⟩

end ScopeAndBenchmarks

end Papers.arxiv_2605_09489
