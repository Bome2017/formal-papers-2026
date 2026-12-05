module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Caballero and Diego Villamizar, "On the cycle structure of the symmetric tensor power
of permutations", arXiv:2605.27214, https://arxiv.org/abs/2605.27214. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2605_27214.Compositions
public import Papers.arxiv_2605_27214.EigenvaluesTrace
public import Papers.arxiv_2605_27214.SymTensorPower

/-!
# Fixed Points of Symmetric Tensor Powers of Permutations

Fixed-point counts $\mathrm{Fix}(\sigma^{\odot k})$ from Section 3 of Sebastian Caballero and Diego
Villamizar, *"On the cycle structure of the symmetric tensor power of permutations"*
(`arXiv:2605.27214`): opening benchmarks and orbit-constancy of `multiplicityVec`, the general
cycle-type formula (Thm. 3.5), involution fixed points (Thm. 3.1), transposition identities and
two-cycle counts (Rem. 3.1, Cor. 3.2), and single-cycle recursion `cycleFixCount_rec` (Thm. 3.3,
Ex. 3.4).

## Main declarations

- `Papers.arxiv_2605_27214.fixCount_fin6_example`,
  `Papers.arxiv_2605_27214.fixCount_swap_zero_one_mul_swap_three_five`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_id_fin`,
  `Papers.arxiv_2605_27214.permSymTensorPower_sq_eq_one_of_sq_eq_one`,
  `Papers.arxiv_2605_27214.orderOf_permSymTensorPower_eq_two`,
  `Papers.arxiv_2605_27214.permSymTensorPower_eq_self_iff_multiplicityVec`,
  `Papers.arxiv_2605_27214.permSymTensorPower_eq_self_iff_sameCycle`
- `Papers.arxiv_2605_27214.ringChoose_add_sub_one_eq_natChoose`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_eq_sum_cycleType`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_eq_sum_cycleType_int_ringChoose`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_eq_sum_cycleType_rat_ringChoose`
- `Papers.arxiv_2605_27214.fixCount_add_two_mul_cycleCount_two`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_prod_disjoint_swaps`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_of_involution`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_of_involution_ringChoose`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_swap`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_swap_eq_hsymm`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_swap_eq_alternating_sum`,
  `Papers.arxiv_2605_27214.cycleCount_permSymTensorPower_swap_two`,
  `Papers.arxiv_2605_27214.cycleCount_permSymTensorPower_swap_two_of_three_le`
- `Papers.arxiv_2605_27214.cycleFixCount`, `Papers.arxiv_2605_27214.cycleFixCount_zero_right`,
  `Papers.arxiv_2605_27214.cycleFixCount_one`, `Papers.arxiv_2605_27214.cycleFixCount_self`,
  `Papers.arxiv_2605_27214.cycleFixCount_rec`, `Papers.arxiv_2605_27214.cycleFixCount_def`,
  `Papers.arxiv_2605_27214.cycleFixCount_succ_step`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_eq_cycleFixCount_of_isCycle`,
  `Papers.arxiv_2605_27214.cycleFixCount_three_two`,
  `Papers.arxiv_2605_27214.cycleFixCount_three_two_examples`

## Source correspondence

- §3 (`main.tex`, lines 253–255): `fixCount_fin6_example`, `fixCount_permSymTensorPower_id_fin`,
  `permSymTensorPower_sq_eq_one_of_sq_eq_one`, `orderOf_permSymTensorPower_eq_two`.
- §3 Thm. 3.1 `\label{theo:FixedInvoGeneral}` (`main.tex`, lines 257–269):
  `fixCount_permSymTensorPower_prod_disjoint_swaps`, `fixCount_permSymTensorPower_of_involution`.
- §3 Rem. 3.1 `\label{rem:invo}` & Cor. 3.2 (`main.tex`, lines 270–288):
  `fixCount_permSymTensorPower_swap`, `fixCount_permSymTensorPower_swap_eq_hsymm`,
  `fixCount_permSymTensorPower_swap_eq_alternating_sum`, `cycleCount_permSymTensorPower_swap_two`,
  `cycleCount_permSymTensorPower_swap_two_of_three_le`.
- §3 Thm. 3.3 `\label{theorem_recursion_fix}` & Ex. 3.4 (`main.tex`, lines 301–346):
  `cycleFixCount`, `cycleFixCount_rec`, `cycleFixCount_three_two`.
- §3 Thm. 3.5 `\label{theo:generalFix}` (`main.tex`, lines 349–359):
  `fixCount_permSymTensorPower_eq_sum_cycleType`,
  `fixCount_permSymTensorPower_eq_sum_cycleType_int_ringChoose`,
  `fixCount_permSymTensorPower_eq_sum_cycleType_rat_ringChoose`.

## Formalization Notes

In Section 3 Corollary 3.2 (`main.tex`, line 286), rewriting $\binom{k-2\ell+n-3}{k-2\ell}$ with
lower index $n - 3$ as $\binom{k-2\ell+n-3}{n-3}$ requires $3 \le n$
(`cycleCount_permSymTensorPower_swap_two_of_three_le`), whereas lower index $k - 2\ell$ holds for
all $2 \le n$ (`cycleCount_permSymTensorPower_swap_two`); see `Errata.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_27214

/-- Concrete benchmark $\mathrm{Fix}(2\,1\,3\,6\,5\,4) = 2$ in $\mathfrak{S}_6$. -/
theorem fixCount_fin6_example (σ : Equiv.Perm (Fin 6))
    (hσ : (⇑σ : Fin 6 → Fin 6) = ![1, 0, 2, 5, 4, 3]) : fixCount σ = 2 := by
  rw [fixCount_def]; simp_rw [show ∀ x : Fin 6, (σ x = x) ↔
    (![1, 0, 2, 5, 4, 3] : Fin 6 → Fin 6) x = x from fun x ↦ by rw [hσ]]; decide

/-- Explicit realization of $2\,1\,3\,6\,5\,4 \in \mathfrak{S}_6$ as $(0\,1)(3\,5)$. -/
theorem fixCount_swap_zero_one_mul_swap_three_five :
    (⇑(Equiv.swap (0 : Fin 6) 1 * Equiv.swap 3 5 : Equiv.Perm (Fin 6)) : Fin 6 → Fin 6) =
      ![1, 0, 2, 5, 4, 3] ∧ fixCount (Equiv.swap (0 : Fin 6) 1 * Equiv.swap 3 5) = 2 := by
  have h : (⇑(Equiv.swap (0 : Fin 6) 1 * Equiv.swap 3 5 : Equiv.Perm (Fin 6)) : Fin 6 → Fin 6) =
      ![1, 0, 2, 5, 4, 3] := by ext x; fin_cases x <;> decide
  exact ⟨h, fixCount_fin6_example _ h⟩

/-- Fixed-point count of $\mathrm{Id}^{\odot k}$ on $\mathrm{Fin}\,n$ equals $\binom{n+k-1}{k}$. -/
theorem fixCount_permSymTensorPower_id_fin (n k : ℕ) :
    fixCount (permSymTensorPower (1 : Equiv.Perm (Fin n)) k) = (n + k - 1).choose k := by
  rw [permSymTensorPower_one, fixCount_one, card_sym_fin_eq_choose]

/-- If $\sigma^2 = 1$, then $(\sigma^{\odot k})^2 = 1$. -/
theorem permSymTensorPower_sq_eq_one_of_sq_eq_one {α : Type*} {σ : Equiv.Perm α} (hσ : σ ^ 2 = 1)
    (k : ℕ) : (permSymTensorPower σ k) ^ 2 = 1 := by
  rw [← permSymTensorPower_pow, hσ, permSymTensorPower_one]

/-- For $\sigma^2 = 1$ with $\sigma \ne 1$ and $1 \le k$, $\mathrm{ord}(\sigma^{\odot k}) = 2$. -/
theorem orderOf_permSymTensorPower_eq_two {α : Type*} {σ : Equiv.Perm α} (hσ : σ ^ 2 = 1)
    (hne : σ ≠ 1) {k : ℕ} (hk : 1 ≤ k) : orderOf (permSymTensorPower σ k) = 2 := by
  rw [orderOf_permSymTensorPower σ hk, orderOf_eq_prime hσ hne]

/-- $\sigma^{\odot k}(x) = x$ iff $m_{\sigma(i)}(x) = m_i(x)$ for all $i \in \alpha$. -/
theorem permSymTensorPower_eq_self_iff_multiplicityVec {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (k : ℕ) (x : Sym α k) :
    permSymTensorPower σ k x = x ↔ ∀ i : α, multiplicityVec x (σ i) = multiplicityVec x i := by
  rw [permSymTensorPower_apply, ext_multiplicityVec]
  refine ⟨fun h i ↦ (h (σ i)).symm.trans (multiplicityVec_map_perm σ x i), fun h j ↦ ?_⟩
  rw [← σ.apply_symm_apply j, multiplicityVec_map_perm, h (σ.symm j)]

private theorem eq_of_forall_perm_eq {α β : Type*} {σ : Equiv.Perm α} {v : α → β}
    (hv : ∀ i, v (σ i) = v i) {i j : α} (hij : σ.SameCycle i j) : v i = v j := by
  obtain ⟨m, rfl⟩ := hij; induction m using Int.induction_on with
  | zero => simp
  | succ d ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hv, ih]
  | pred d ih =>
    have hinv : ∀ a : α, v (σ⁻¹ a) = v a := fun a ↦ by simpa using (hv (σ⁻¹ a)).symm
    rw [show -(d : ℤ) - 1 = -1 + -(d : ℤ) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      hinv, ih]

/-- $\sigma^{\odot k}(x) = x$ iff `multiplicityVec x` is constant on `SameCycle σ` orbits. -/
theorem permSymTensorPower_eq_self_iff_sameCycle {α : Type*} [DecidableEq α] (σ : Equiv.Perm α)
    (k : ℕ) (x : Sym α k) : permSymTensorPower σ k x = x ↔
      ∀ i j : α, σ.SameCycle i j → multiplicityVec x i = multiplicityVec x j := by
  rw [permSymTensorPower_eq_self_iff_multiplicityVec]
  exact ⟨fun h _ _ hij ↦ eq_of_forall_perm_eq h hij, fun h i ↦ (h i (σ i) ⟨1, by simp⟩).symm⟩

private theorem fixCount_permSymTensorPower_eq_card_piAntidiag {n : ℕ} (σ : Equiv.Perm (Fin n))
    (k : ℕ) : fixCount (permSymTensorPower σ k) =
      ((Finset.piAntidiag (Finset.univ : Finset (Fin n)) k).filter
        fun v ↦ ∀ i : Fin n, v (σ i) = v i).card := by
  rw [fixCount_def]
  refine Finset.card_bij (fun x _ ↦ (piAntidiagEquiv (α := Fin n) k x).val)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨(piAntidiagEquiv (α := Fin n) k x).prop, ?_⟩)
    (fun _ _ _ _ h ↦ (piAntidiagEquiv (α := Fin n) k).injective (Subtype.ext h)) ?_
  · rw [coe_piAntidiagEquiv_apply]
    exact (permSymTensorPower_eq_self_iff_multiplicityVec σ k x).mp (Finset.mem_filter.mp hx).2
  · intro v hv; rw [Finset.mem_filter] at hv
    let x := (piAntidiagEquiv (α := Fin n) k).symm ⟨v, hv.1⟩
    have ha := congrArg Subtype.val ((piAntidiagEquiv (α := Fin n) k).apply_symm_apply ⟨v, hv.1⟩)
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, ha⟩
    rw [permSymTensorPower_eq_self_iff_multiplicityVec]
    simpa only [(coe_piAntidiagEquiv_apply k x).symm.trans ha] using hv.2

private theorem card_piAntidiag_eq_choose {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) :
    (Finset.piAntidiag S m).card = (m + S.card - 1).choose m := by
  have hs : S = (Finset.univ : Finset ↥S).map ⟨Subtype.val, Subtype.val_injective⟩ := by ext; simp
  rw [← Finset.map_sym_eq_piAntidiag, Finset.card_map, hs, Finset.sym_map, Finset.card_map,
    Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe, ← hs, add_comm]

/-- Over any binomial ring, `Ring.choose (s + c - 1) s = ((s + c - 1).choose s : R)`. -/
theorem ringChoose_add_sub_one_eq_natChoose {R : Type*} [Ring R] [BinomialRing R] (s c : ℕ) :
    Ring.choose ((s : R) + (c : R) - 1) s = ((s + c - 1).choose s : R) := by
  rcases s with _ | s; · simp
  rw [show ((s + 1 : ℕ) : R) + (c : R) - 1 = ((s + 1 + c - 1 : ℕ) : R) by
    rw [show s + 1 + c - 1 = s + c by omega]; push_cast; abel, Ring.choose_natCast]

/-- Theorem 3.5: for $\sigma \in \mathfrak{S}_n$ with
$c_\ell = C_\ell(\sigma)$, $\mathrm{Fix}(\sigma^{\odot k}) =
\sum_{s_1 + 2s_2 + \dots + n s_n = k} \prod_{\ell=1}^n \binom{s_\ell + c_\ell - 1}{s_\ell}$. -/
theorem fixCount_permSymTensorPower_eq_sum_cycleType (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    fixCount (permSymTensorPower σ k) = ∑ s ∈ (Fintype.piFinset fun _ : Fin n ↦
        Finset.range (k + 1)).filter (fun s ↦ ∑ i : Fin n, (i.val + 1) * s i = k),
      ∏ i : Fin n, (s i + cycleCount σ (i.val + 1) - 1).choose (s i) := by
  let V_fix := (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k).filter
    fun v ↦ ∀ i : Fin n, v (σ i) = v i
  have hV : fixCount (permSymTensorPower σ k) = V_fix.card :=
    fixCount_permSymTensorPower_eq_card_piAntidiag σ k
  let S_valid : Finset (Fin n → ℕ) := (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
    fun s ↦ ∑ i : Fin n, (i.val + 1) * s i = k
  change fixCount (permSymTensorPower σ k) = ∑ s ∈ S_valid, _; rw [hV]; classical
  let Ω := MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin n)
  let mkΩ : Fin n → Ω := Quotient.mk''
  have hmk_eq : ∀ a b : Fin n, mkΩ a = mkΩ b ↔ σ.SameCycle a b := fun _ _ ↦
    Quotient.eq''.trans (Equiv.Perm.orbitRel_zpowers_apply σ)
  let fib (ω : Ω) : Finset (Fin n) := Finset.univ.filter fun a ↦ mkΩ a = ω
  have hcard_fib : ∀ ω : Ω, (fib ω).card = Nat.card ω.orbit := fun ω ↦ by
    have heq : (fib ω : Type _) ≃ ω.orbit := Equiv.subtypeEquivRight fun a ↦ by
      rw [Finset.mem_filter]; exact ⟨fun h ↦ MulAction.orbitRel.Quotient.mem_orbit.mpr h.2,
        fun h ↦ ⟨Finset.mem_univ a, MulAction.orbitRel.Quotient.mem_orbit.mp h⟩⟩
    rw [← Fintype.card_coe, Fintype.card_congr heq, Nat.card_eq_fintype_card]
  have hpos_orbit : ∀ ω : Ω, 1 ≤ Nat.card ω.orbit ∧ Nat.card ω.orbit ≤ n := fun ω ↦ by
    obtain ⟨a, ha⟩ := Quotient.exists_rep ω
    have hle := Finset.card_le_card (Finset.subset_univ (fib ω))
    rw [Finset.card_univ, Fintype.card_fin] at hle; rw [← hcard_fib]
    exact ⟨Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩, hle⟩
  let lenIdx (ω : Ω) : Fin n := ⟨Nat.card ω.orbit - 1, by have := hpos_orbit ω; omega⟩
  let Ω_set (i : Fin n) : Finset Ω := Finset.univ.filter fun ω : Ω ↦ lenIdx ω = i
  have hcard_Ω : ∀ i : Fin n, (Ω_set i).card = cycleCount σ (i.val + 1) := fun i ↦ by
    rw [cycleCount_def, Equiv.Perm.fullCycleType_eq_map_card_orbit, Multiset.count_map]
    dsimp only [Ω_set, Finset.filter]; rw [Finset.card_mk]; congr 1
    exact Multiset.filter_congr fun ω _ ↦ by
      have := hpos_orbit ω; simp only [lenIdx, Fin.ext_iff]; omega
  have hsum_lift : ∀ q : Ω → ℕ, (∑ a : Fin n, q (mkΩ a)) = ∑ ω : Ω, Nat.card ω.orbit * q ω :=
    fun q ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (g := mkΩ) (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
          Finset.sum_const, smul_eq_mul, hcard_fib]
  let Q_valid : Finset (Ω → ℕ) := (Fintype.piFinset fun _ : Ω ↦ Finset.range (k + 1)).filter
    fun q ↦ ∑ ω : Ω, Nat.card ω.orbit * q ω = k
  have hstepA : V_fix.card = Q_valid.card := by
    refine Finset.card_bij (fun v hv ↦ Quotient.lift v fun a b hab ↦
        eq_of_forall_perm_eq (Finset.mem_filter.mp hv).2 ((hmk_eq a b).mp (Quotient.sound hab)))
      ?_ (fun _ _ _ _ h ↦ funext fun a ↦ congrFun h (mkΩ a)) ?_
    · intro v hv; dsimp only [V_fix] at hv; rw [Finset.mem_filter, Finset.mem_piAntidiag] at hv
      let q : Ω → ℕ := Quotient.lift v fun a b hab ↦
        eq_of_forall_perm_eq hv.2 ((hmk_eq a b).mp (Quotient.sound hab))
      have hsumq : ∑ ω : Ω, Nat.card ω.orbit * q ω = k := (hsum_lift q).symm.trans hv.1.1
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun ω ↦ Finset.mem_range.mpr ?_, hsumq⟩
      have := Nat.le_mul_of_pos_left (q ω) (hpos_orbit ω).1
      have := Finset.single_le_sum (f := fun ω' : Ω ↦ Nat.card ω'.orbit * q ω')
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ω); change q ω < k + 1; omega
    · intro q hq; dsimp only [Q_valid] at hq; rw [Finset.mem_filter] at hq
      exact ⟨fun a ↦ q (mkΩ a), Finset.mem_filter.mpr
        ⟨Finset.mem_piAntidiag.mpr ⟨(hsum_lift q).trans hq.2, fun a _ ↦ Finset.mem_univ a⟩,
          fun a ↦ congrArg q ((hmk_eq (σ a) a).mpr ⟨-1, by simp⟩)⟩,
        funext fun ω ↦ by obtain ⟨a, rfl⟩ := Quotient.exists_rep ω; rfl⟩
  let proj (q : Ω → ℕ) (i : Fin n) : ℕ := ∑ ω ∈ Ω_set i, q ω
  have hsum_proj : ∀ q : Ω → ℕ,
      (∑ ω : Ω, Nat.card ω.orbit * q ω) = ∑ i : Fin n, (i.val + 1) * proj q i := fun q ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := lenIdx) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω hω ↦ by
      have hlen : (lenIdx ω).val = i.val := congrArg Fin.val (Finset.mem_filter.mp hω).2
      have := (hpos_orbit ω).1; dsimp only [lenIdx] at hlen
      rw [show Nat.card ω.orbit = i.val + 1 by omega]
  have hmaps : ∀ q ∈ Q_valid, proj q ∈ S_valid := fun q hq ↦ by
    dsimp only [Q_valid, S_valid] at hq ⊢; rw [Finset.mem_filter] at hq ⊢
    have hsum : ∑ i : Fin n, (i.val + 1) * proj q i = k := (hsum_proj q).symm.trans hq.2
    refine ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, hsum⟩
    have := Nat.le_mul_of_pos_left (proj q i) (by omega : 0 < i.val + 1)
    have := Finset.single_le_sum (f := fun j : Fin n ↦ (j.val + 1) * proj q j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
  rw [hstepA, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  dsimp only [S_valid] at hs; rw [Finset.mem_filter] at hs
  have hfib_card : (Q_valid.filter fun q ↦ proj q = s).card =
      (Fintype.piFinset fun i : Fin n ↦ Finset.piAntidiag (Ω_set i) (s i)).card := by
    refine Finset.card_bij (fun q _ (i : Fin n) (ω : Ω) ↦ if ω ∈ Ω_set i then q ω else 0) ?_
      (fun q₁ _ q₂ _ h ↦ funext fun ω ↦ by
        have hω : ω ∈ Ω_set (lenIdx ω) := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩
        simpa [hω] using congrFun (congrFun h (lenIdx ω)) ω) ?_
    · intro q hq; rw [Finset.mem_filter] at hq
      refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_piAntidiag.mpr ⟨?_,
        fun ω hne ↦ by by_contra hnot; simp [hnot] at hne⟩
      have hsum : (∑ ω ∈ Ω_set i, if ω ∈ Ω_set i then q ω else 0) = proj q i :=
        Finset.sum_congr rfl fun ω hω ↦ by simp [hω]
      rw [hsum, congrFun hq.2 i]
    · intro F hF
      have hFi : ∀ i : Fin n, F i ∈ Finset.piAntidiag (Ω_set i) (s i) := Fintype.mem_piFinset.mp hF
      let q : Ω → ℕ := fun ω ↦ F (lenIdx ω) ω
      have hp : proj q = s := funext fun i ↦ by
        dsimp only [proj, q]
        rw [Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2],
          (Finset.mem_piAntidiag.mp (hFi i)).1]
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun ω ↦ Finset.mem_range.mpr (by
          have hmem : ω ∈ Ω_set (lenIdx ω) := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩
          have h1 : q ω ≤ ∑ ω' ∈ Ω_set (lenIdx ω), F (lenIdx ω) ω' :=
            Finset.single_le_sum (f := F (lenIdx ω)) (fun _ _ ↦ Nat.zero_le _) hmem
          rw [(Finset.mem_piAntidiag.mp (hFi (lenIdx ω))).1] at h1
          have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hs.1 (lenIdx ω)); omega),
        by rw [hsum_proj, hp, hs.2]⟩, hp⟩, funext fun i ↦ funext fun ω ↦ ?_⟩
      by_cases hω : ω ∈ Ω_set i
      · simp only [hω, ↓reduceIte, q, (Finset.mem_filter.mp hω).2]
      · simp only [hω, ↓reduceIte]; by_contra hne
        exact hω ((Finset.mem_piAntidiag.mp (hFi i)).2 ω (Ne.symm hne))
  rw [hfib_card, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [card_piAntidiag_eq_choose, hcard_Ω]

private theorem fixCount_permSymTensorPower_eq_sum_cycleType_ringChoose {R : Type*} [CommRing R]
    [BinomialRing R] (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    (fixCount (permSymTensorPower σ k) : R) =
      ∑ s ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
          (fun s ↦ ∑ i : Fin n, (i.val + 1) * s i = k),
        ∏ i : Fin n, Ring.choose ((s i : R) + (cycleCount σ (i.val + 1) : R) - 1) (s i) := by
  rw [fixCount_permSymTensorPower_eq_sum_cycleType, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (Nat.cast_prod _ _).trans
    (Finset.prod_congr rfl fun _ _ ↦ (ringChoose_add_sub_one_eq_natChoose _ _).symm)

/-- Integer `Ring.choose` companion to Theorem 3.5. -/
theorem fixCount_permSymTensorPower_eq_sum_cycleType_int_ringChoose (n k : ℕ)
    (σ : Equiv.Perm (Fin n)) : (fixCount (permSymTensorPower σ k) : ℤ) =
      ∑ s ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
          (fun s ↦ ∑ i : Fin n, (i.val + 1) * s i = k),
        ∏ i : Fin n, Ring.choose ((s i : ℤ) + (cycleCount σ (i.val + 1) : ℤ) - 1) (s i) :=
  fixCount_permSymTensorPower_eq_sum_cycleType_ringChoose n k σ

/-- Rational `Ring.choose` companion to Theorem 3.5. -/
theorem fixCount_permSymTensorPower_eq_sum_cycleType_rat_ringChoose (n k : ℕ)
    (σ : Equiv.Perm (Fin n)) : (fixCount (permSymTensorPower σ k) : ℚ) =
      ∑ s ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
          (fun s ↦ ∑ i : Fin n, (i.val + 1) * s i = k),
        ∏ i : Fin n, Ring.choose ((s i : ℚ) + (cycleCount σ (i.val + 1) : ℚ) - 1) (s i) :=
  fixCount_permSymTensorPower_eq_sum_cycleType_ringChoose n k σ

/-- Involution partition: for $\sigma^2 = 1$, $\mathrm{Fix}(\sigma) + 2 C_2(\sigma) = |\alpha|$. -/
theorem fixCount_add_two_mul_cycleCount_two {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (hσ : σ ^ 2 = 1) : fixCount σ + 2 * cycleCount σ 2 = Fintype.card α := by
  by_cases hcard : Fintype.card α < 2
  · have hsup : σ.support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      absurd (Fintype.one_lt_card_iff.mpr ⟨x, σ x, Ne.symm (Equiv.Perm.mem_support.mp hx)⟩)
        (by omega)
    rw [cycleCount_eq_zero_of_gt_card σ hcard, fixCount_eq_card_sub_support, hsup,
      Finset.card_empty]; omega
  · have honly : ∀ s ∈ σ.fullCycleType, s = 1 ∨ s = 2 := fun s hs ↦
      (Nat.dvd_prime Nat.prime_two).mp ((Equiv.Perm.dvd_of_mem_parts_partition
        (by rwa [Equiv.Perm.fullCycleType_def] at hs)).trans (orderOf_dvd_of_pow_eq_one hσ))
    have hsum := sum_mul_cycleCount σ
    have hpair : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (Fintype.card α) := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      rw [Finset.mem_singleton.mp hx]; exact Finset.mem_Icc.mpr ⟨by decide, by omega⟩
    rw [← Finset.sum_subset hpair] at hsum
    · rwa [Finset.sum_pair (by decide), one_mul, cycleCount_one_eq_fixCount] at hsum
    · intro s _ hs; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      rw [cycleCount_def, Multiset.count_eq_zero.mpr fun h ↦ (honly s h).elim hs.1 hs.2, mul_zero]

private theorem prod_disjoint_swaps_apply {n r : ℕ} {a b : Fin r → Fin n}
    (hab : Function.Injective (Sum.elim a b)) :
    (∀ j : Fin r, (List.ofFn fun i : Fin r ↦ Equiv.swap (a i) (b i)).prod (a j) = b j ∧
      (List.ofFn fun i : Fin r ↦ Equiv.swap (a i) (b i)).prod (b j) = a j) ∧
      ∀ x : Fin n, x ∉ Finset.univ.image (Sum.elim a b) →
        (List.ofFn fun i : Fin r ↦ Equiv.swap (a i) (b i)).prod x = x := by
  induction r with
  | zero => exact ⟨fun j ↦ Fin.elim0 j, fun x _ ↦ by simp⟩
  | succ r ih =>
    let a' : Fin r → Fin n := fun i ↦ a i.succ; let b' : Fin r → Fin n := fun i ↦ b i.succ
    let liftS : Fin r ⊕ Fin r → Fin (r + 1) ⊕ Fin (r + 1) := Sum.map Fin.succ Fin.succ
    have hcomp : Sum.elim a' b' = Sum.elim a b ∘ liftS := by ext (_ | _) <;> rfl
    have hstep := ih (a := a') (b := b')
      (hcomp ▸ hab.comp (Sum.map_injective.mpr ⟨Fin.succ_injective _, Fin.succ_injective _⟩))
    have hnot : ∀ u, (∀ s, liftS s ≠ u) → Sum.elim a b u ∉ Finset.univ.image (Sum.elim a' b') :=
      fun u hu hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨s, _, hs⟩; exact hu s (hab (by rwa [hcomp] at hs))
    have ha0 := hnot (Sum.inl 0) (by rintro (_ | _) h <;> simp [liftS] at h)
    have hb0 := hnot (Sum.inr 0) (by rintro (_ | _) h <;> simp [liftS] at h)
    refine ⟨fun j ↦ ?_, fun x hx ↦ ?_⟩
    · rw [List.ofFn_succ, List.prod_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      refine Fin.cases (by rw [hstep.2 (a 0) ha0, hstep.2 (b 0) hb0, Equiv.swap_apply_left,
        Equiv.swap_apply_right]; exact ⟨rfl, rfl⟩) (fun j' ↦ ?_) j
      rw [(hstep.1 j').1, (hstep.1 j').2]
      exact ⟨Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ ha0 (Finset.mem_image.mpr ⟨Sum.inr j', Finset.mem_univ _, h⟩))
        (fun h ↦ hb0 (Finset.mem_image.mpr ⟨Sum.inr j', Finset.mem_univ _, h⟩)),
        Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ ha0 (Finset.mem_image.mpr ⟨Sum.inl j', Finset.mem_univ _, h⟩))
        (fun h ↦ hb0 (Finset.mem_image.mpr ⟨Sum.inl j', Finset.mem_univ _, h⟩))⟩
    · have hx' : x ∉ Finset.univ.image (Sum.elim a' b') := fun h ↦ hx <| by
        rcases Finset.mem_image.mp h with ⟨s, _, rfl⟩
        exact Finset.mem_image.mpr ⟨liftS s, Finset.mem_univ _, by rw [hcomp]; rfl⟩
      rw [List.ofFn_succ, List.prod_cons, Equiv.Perm.mul_apply, hstep.2 x hx']
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hx (Finset.mem_image.mpr ⟨Sum.inl 0, Finset.mem_univ _, h.symm⟩))
        (fun h ↦ hx (Finset.mem_image.mpr ⟨Sum.inr 0, Finset.mem_univ _, h.symm⟩))

/-- Theorem 3.1 in explicit disjoint-transpositions form
$\sigma = (a_1\,b_1)\cdots(a_r\,b_r)$, proved via the two-stage stars-and-bars decomposition. -/
theorem fixCount_permSymTensorPower_prod_disjoint_swaps {n r : ℕ} {a b : Fin r → Fin n}
    (hab : Function.Injective (Sum.elim a b)) (k : ℕ) :
    fixCount (permSymTensorPower (List.ofFn fun j : Fin r ↦ Equiv.swap (a j) (b j)).prod k) =
      ∑ ℓ ∈ Finset.range (k / 2 + 1),
        (ℓ + r - 1).choose ℓ * (k - 2 * ℓ + n - 2 * r - 1).choose (k - 2 * ℓ) := by
  let τ := (List.ofFn fun j : Fin r ↦ Equiv.swap (a j) (b j)).prod
  have hact := prod_disjoint_swaps_apply hab
  let S : Finset (Fin n) := Finset.univ.image (Sum.elim a b)
  have hS_card : S.card = 2 * r := by
    rw [Finset.card_image_of_injective _ hab, Finset.card_univ, Fintype.card_sum]; simp; omega
  have h2rn : 2 * r ≤ n := by
    have hle := Finset.card_le_card (Finset.subset_univ S); simpa [hS_card] using hle
  have hsum_S : ∀ v : Fin n → ℕ, ∑ x ∈ S, v x = ∑ j : Fin r, v (a j) + ∑ j : Fin r, v (b j) :=
    fun v ↦ (Finset.sum_image fun _ _ _ _ h ↦ hab h).trans
      (Fintype.sum_sum_type fun s ↦ v (Sum.elim a b s))
  rw [fixCount_permSymTensorPower_eq_card_piAntidiag]
  let V_fix := (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k).filter
    fun v ↦ ∀ i : Fin n, v (τ i) = v i
  let level (v : Fin n → ℕ) : ℕ := ∑ j : Fin r, v (a j)
  have hsplit : ∀ v ∈ V_fix, 2 * level v + ∑ x ∈ Sᶜ, v x = k := fun v hv ↦ by
    dsimp only [V_fix] at hv; rw [Finset.mem_filter, Finset.mem_piAntidiag] at hv
    have hs := (Finset.sum_add_sum_compl S v).trans hv.1.1
    have hvb : ∑ j : Fin r, v (b j) = ∑ j : Fin r, v (a j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← (hact.1 j).1]; exact hv.2 (a j)
    rw [hsum_S, hvb] at hs; dsimp only [level]; omega
  have hmaps : ∀ v ∈ V_fix, level v ∈ Finset.range (k / 2 + 1) := fun v hv ↦
    Finset.mem_range.mpr (by have := hsplit v hv; omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_; rw [Finset.mem_range] at hℓ
  have hfib : (V_fix.filter fun v ↦ level v = ℓ).card =
      (Finset.piAntidiag (Finset.univ : Finset (Fin r)) ℓ ×ˢ
        Finset.piAntidiag Sᶜ (k - 2 * ℓ)).card := by
    refine Finset.card_bij
      (fun v _ ↦ (fun j : Fin r ↦ v (a j), fun x : Fin n ↦ if x ∈ Sᶜ then v x else 0)) ?_ ?_ ?_
    · intro v hv; rw [Finset.mem_filter] at hv; have hs := hsplit v hv.1; rw [hv.2] at hs
      refine Finset.mem_product.mpr ⟨Finset.mem_piAntidiag.mpr ⟨hv.2, fun j _ ↦ Finset.mem_univ j⟩,
        Finset.mem_piAntidiag.mpr ⟨?_, fun x hx ↦ by by_contra hnot; simp [hnot] at hx⟩⟩
      have hsc : (∑ x ∈ Sᶜ, if x ∈ Sᶜ then v x else 0) = ∑ x ∈ Sᶜ, v x :=
        Finset.sum_congr rfl fun x hx ↦ by simp [hx]
      rw [hsc]; omega
    · intro v₁ hv₁ v₂ hv₂ h
      have hv1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
      have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
      ext x; by_cases hx : x ∈ S
      · rcases Finset.mem_image.mp hx with ⟨j | j, _, rfl⟩
        · exact congrFun (congrArg Prod.fst h) j
        · dsimp only [Sum.elim_inr]; rw [← (hact.1 j).1, hv1 (a j), hv2 (a j)]
          exact congrFun (congrArg Prod.fst h) j
      · simpa [Finset.mem_compl.mpr hx] using congrFun (congrArg Prod.snd h) x
    · rintro ⟨q, p⟩ hqp
      rw [Finset.mem_product, Finset.mem_piAntidiag, Finset.mem_piAntidiag] at hqp
      let v : Fin n → ℕ := fun x ↦
        if hx : x ∈ S then (Sum.elim q q) (Finset.mem_image.mp hx).choose else p x
      have hvab : ∀ s : Fin r ⊕ Fin r, v (Sum.elim a b s) = Sum.elim q q s := fun s ↦ by
        have hx : Sum.elim a b s ∈ S := Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
        dsimp only [v]; simp only [hx, ↓reduceDIte, hab (Finset.mem_image.mp hx).choose_spec.2]
      have hva : ∀ j : Fin r, v (a j) = q j := fun j ↦ hvab (Sum.inl j)
      have hvb : ∀ j : Fin r, v (b j) = q j := fun j ↦ hvab (Sum.inr j)
      have hvc : ∀ x ∈ Sᶜ, v x = p x := fun x hx ↦ by simp [v, Finset.mem_compl.mp hx]
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr
        ⟨?_, fun x _ ↦ Finset.mem_univ x⟩, ?_⟩, by simp_rw [level, hva]; exact hqp.1.1⟩, ?_⟩
      · rw [← Finset.sum_add_sum_compl S v, hsum_S, Finset.sum_congr rfl (fun j _ ↦ hva j),
          Finset.sum_congr rfl (fun j _ ↦ hvb j), Finset.sum_congr rfl hvc, hqp.1.1, hqp.2.1]; omega
      · intro x; by_cases hx : x ∈ S
        · rcases Finset.mem_image.mp hx with ⟨j | j, _, rfl⟩ <;>
            simp only [Sum.elim_inl, Sum.elim_inr, τ, (hact.1 j).1, (hact.1 j).2, hva, hvb]
        · dsimp only [τ]; rw [hact.2 x hx]
      · refine Prod.ext (funext hva) (funext fun x ↦ ?_)
        by_cases hx : x ∈ Sᶜ; · simp [hx, hvc x hx]
        simp only [hx, ↓reduceIte]; by_contra hne; exact hx (hqp.2.2 x (Ne.symm hne))
  rw [hfib, Finset.card_product, card_piAntidiag_eq_choose, card_piAntidiag_eq_choose,
    Finset.card_univ, Fintype.card_fin, Finset.card_compl, Fintype.card_fin, hS_card]
  congr 2; omega

private theorem cycleType_of_sq_eq_one {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    (hσ : σ ^ 2 = 1) : σ.cycleType = Multiset.replicate (cycleCount σ 2) 2 := by
  have honly : ∀ m ∈ σ.cycleType, m = 2 := fun m hm ↦ by
    have := Equiv.Perm.two_le_of_mem_cycleType hm
    have := Nat.le_of_dvd (by decide)
      ((Equiv.Perm.dvd_of_mem_cycleType hm).trans (orderOf_dvd_of_pow_eq_one hσ)); omega
  rw [cycleCount_of_ne_one σ (by decide), Multiset.eq_replicate]
  exact ⟨(Multiset.count_eq_card.mpr fun x hx ↦ (honly x hx).symm).symm, honly⟩

/-- Theorem 3.1 (`\label{theo:FixedInvoGeneral}`, Eq. `\label{eq:FixInvo}`): for $\sigma^2 = 1$ in
$\mathfrak{S}_n$ with $C_2(\sigma) = r$, $\mathrm{Fix}(\sigma^{\odot k}) =
\sum_{\ell = 0}^{\lfloor k/2 \rfloor} \binom{\ell + r - 1}{\ell}
\binom{k - 2\ell + n - 2r - 1}{k - 2\ell}$. -/
theorem fixCount_permSymTensorPower_of_involution {n r : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ^ 2 = 1) (hc : cycleCount σ 2 = r) (k : ℕ) :
    fixCount (permSymTensorPower σ k) = ∑ ℓ ∈ Finset.range (k / 2 + 1),
      (ℓ + r - 1).choose ℓ * (k - 2 * ℓ + n - 2 * r - 1).choose (k - 2 * ℓ) := by
  have hpart := fixCount_add_two_mul_cycleCount_two hσ; rw [Fintype.card_fin, hc] at hpart
  let a₀ : Fin r → Fin n := fun j ↦ ⟨2 * j.val, by omega⟩
  let b₀ : Fin r → Fin n := fun j ↦ ⟨2 * j.val + 1, by omega⟩
  have hab₀ : Function.Injective (Sum.elim a₀ b₀) := by
    rintro (i | i) (j | j) h <;> simp [a₀, b₀, Fin.ext_iff] at h ⊢ <;> omega
  let τ₀ := (List.ofFn fun j : Fin r ↦ Equiv.swap (a₀ j) (b₀ j)).prod
  have hact₀ := prod_disjoint_swaps_apply hab₀
  have hτ₀_sq : τ₀ ^ 2 = 1 := by
    ext x; rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]; dsimp only [τ₀]
    by_cases hx : x ∈ Finset.univ.image (Sum.elim a₀ b₀)
    · rcases Finset.mem_image.mp hx with ⟨j | j, _, rfl⟩ <;>
        simp only [Sum.elim_inl, Sum.elim_inr, (hact₀.1 j).1, (hact₀.1 j).2]
    · rw [hact₀.2 x hx, hact₀.2 x hx]
  have hk1 := fixCount_permSymTensorPower_prod_disjoint_swaps hab₀ 1
  rw [fixCount_permSymTensorPower_one, show (1 : ℕ) / 2 + 1 = 1 by rfl, Finset.sum_range_one] at hk1
  have hp := fixCount_add_two_mul_cycleCount_two hτ₀_sq
  rw [Fintype.card_fin, show fixCount τ₀ = n - 2 * r by
    simpa [show 1 + n - 2 * r - 1 = n - 2 * r by omega] using hk1] at hp
  have hconj : IsConj σ τ₀ := Equiv.Perm.isConj_iff_cycleType_eq.mpr <| by
    rw [cycleType_of_sq_eq_one hσ, cycleType_of_sq_eq_one hτ₀_sq, hc,
      show cycleCount τ₀ 2 = r by omega]
  rw [fixCount_eq_of_isConj (permSymTensorPower_isConj hconj k)]
  exact fixCount_permSymTensorPower_prod_disjoint_swaps hab₀ k

/-- Rational `Ring.choose` companion to Theorem 3.1. -/
theorem fixCount_permSymTensorPower_of_involution_ringChoose {n r : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ^ 2 = 1) (hc : cycleCount σ 2 = r) (k : ℕ) :
    (fixCount (permSymTensorPower σ k) : ℚ) = ∑ ℓ ∈ Finset.range (k / 2 + 1),
      Ring.choose ((ℓ : ℚ) + (r : ℚ) - 1) ℓ *
        Ring.choose ((k : ℚ) - 2 * (ℓ : ℚ) + (n : ℚ) - 2 * (r : ℚ) - 1) (k - 2 * ℓ) := by
  have hpart := fixCount_add_two_mul_cycleCount_two hσ; rw [Fintype.card_fin, hc] at hpart
  rw [fixCount_permSymTensorPower_of_involution hσ hc k, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_; rw [Finset.mem_range] at hℓ
  rw [Nat.cast_mul, ← ringChoose_add_sub_one_eq_natChoose ℓ r]; congr 1
  have hrat : (k : ℚ) - 2 * (ℓ : ℚ) + (n : ℚ) - 2 * (r : ℚ) - 1 =
      ((k - 2 * ℓ : ℕ) : ℚ) + ((n - 2 * r : ℕ) : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 2 * ℓ ≤ k), Nat.cast_sub (by omega : 2 * r ≤ n)]; push_cast; ring
  rw [show k - 2 * ℓ + n - 2 * r - 1 = (k - 2 * ℓ) + (n - 2 * r) - 1 by omega, hrat,
    ringChoose_add_sub_one_eq_natChoose]

private theorem hsymm_replicate_one (m j : ℕ) :
    PaperLib.Multiset.hsymm (Multiset.replicate m (1 : ℤ)) j = ((m + j - 1).choose j : ℤ) := by
  rw [← show (Finset.univ : Finset (Fin m)).val.map (fun _ ↦ (1 : ℤ)) =
      Multiset.replicate m (1 : ℤ) by simp, PaperLib.Multiset.hsymm_map_univ_eq_sum_sym]
  simp_rw [show ∀ u : Sym (Fin m) j, (u.1.map fun _ ↦ (1 : ℤ)).prod = 1 from fun u ↦
    Multiset.prod_eq_one fun x hx ↦ by rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; rfl]
  simp [card_sym_fin_eq_choose]

private theorem hsymm_one_add_neg_one :
    ∀ j : ℕ, PaperLib.Multiset.hsymm ({1} + {-1} : Multiset ℤ) j = if Even j then 1 else 0
  | 0 | 1 => by simp [PaperLib.Multiset.hsymm_zero_degree, PaperLib.Multiset.hsymm_one_degree]
  | j + 2 => by
    have hc : ({1} + {-1} : Multiset ℤ) = 1 ::ₘ {-1} := rfl
    rw [hc, PaperLib.Multiset.hsymm_cons 1 {-1} (j + 1), PaperLib.Multiset.hsymm_cons 1 {-1} j,
      PaperLib.Multiset.hsymm_singleton, PaperLib.Multiset.hsymm_singleton, ← hc,
      hsymm_one_add_neg_one j]
    simpa only [show (Even (j + 2) ↔ Even j) by simp [Nat.even_add]] using
      (by rw [pow_succ (-1 : ℤ) (j + 1)]; ring :
        (-1 : ℤ) ^ (j + 2) + 1 * ((-1 : ℤ) ^ (j + 1) + 1 * if Even j then 1 else 0) =
          if Even j then 1 else 0)

/-- Remark 3.1: $\mathrm{Fix}((a\,b)^{\odot k}) =
\sum_{\ell = 0}^{\lfloor k/2 \rfloor} \binom{k - 2\ell + n - 3}{k - 2\ell}$ for $a \ne b$. -/
theorem fixCount_permSymTensorPower_swap {n : ℕ} {a b : Fin n} (hab : a ≠ b) (k : ℕ) :
    fixCount (permSymTensorPower (Equiv.swap a b) k) =
      ∑ ℓ ∈ Finset.range (k / 2 + 1), (k - 2 * ℓ + n - 3).choose (k - 2 * ℓ) := by
  have hc : cycleCount (Equiv.swap a b) 2 = 1 := by
    rw [cycleCount_def, Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition_swap hab,
      Multiset.count_cons_self, Multiset.count_replicate, ite_eq_right (by decide : (1 : ℕ) ≠ 2)]
  rw [fixCount_permSymTensorPower_of_involution (by rw [sq, Equiv.swap_mul_self]) hc k]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    simp [show k - 2 * ℓ + n - 2 * 1 - 1 = k - 2 * ℓ + n - 3 by omega]

/-- Remark 3.1 (`\label{rem:invo}`, `hsymm` identity): $\mathrm{Fix}((a\,b)^{\odot k}) =
h_k(\underbrace{1, \dots, 1}_{n-1}, -1)$ over $\mathbb{Z}$. -/
theorem fixCount_permSymTensorPower_swap_eq_hsymm {n : ℕ} {a b : Fin n} (hab : a ≠ b) (k : ℕ) :
    (fixCount (permSymTensorPower (Equiv.swap a b) k) : ℤ) =
      (Multiset.replicate (n - 1) (1 : ℤ) + {-1}).hsymm k := by
  have hn2 : 2 ≤ n := by have := a.isLt; have := b.isLt; by_contra hlt; apply hab; ext; omega
  have hd : Multiset.replicate (n - 1) (1 : ℤ) + {-1} =
      ({1} + {-1}) + Multiset.replicate (n - 2) (1 : ℤ) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Multiset.replicate_succ, ← Multiset.singleton_add]; abel
  dsimp only [Multiset.hsymm]
  rw [hd, PaperLib.Multiset.hsymm_add_eq_sum_range, fixCount_permSymTensorPower_swap hab k,
    Nat.cast_sum]
  simp_rw [hsymm_one_add_neg_one, hsymm_replicate_one, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter]
  refine Finset.sum_nbij (fun ℓ ↦ 2 * ℓ)
    (fun ℓ hℓ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hℓ; omega), ⟨ℓ, by ring⟩⟩)
    (fun _ _ _ _ h ↦ by dsimp only at h; omega)
    (fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj; rcases hj.2 with ⟨ℓ, rfl⟩
      exact ⟨ℓ, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by ring⟩)
    (fun ℓ hℓ ↦ congrArg Nat.cast
      (congrArg (Nat.choose · (k - 2 * ℓ)) (by rw [Finset.mem_range] at hℓ; omega)))

/-- Remark 3.1 (`\label{rem:invo}`, alternating-sum formula):
$\mathrm{Fix}((a\,b)^{\odot k}) = \sum_{\ell=0}^k (-1)^\ell \binom{n + k - \ell - 2}{k - \ell}$. -/
theorem fixCount_permSymTensorPower_swap_eq_alternating_sum {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (k : ℕ) : (fixCount (permSymTensorPower (Equiv.swap a b) k) : ℤ) =
      ∑ ℓ ∈ Finset.range (k + 1), (-1 : ℤ) ^ ℓ * ((n + k - ℓ - 2).choose (k - ℓ) : ℤ) := by
  have hn2 : 2 ≤ n := by have := a.isLt; have := b.isLt; by_contra hlt; apply hab; ext; omega
  rw [fixCount_permSymTensorPower_swap_eq_hsymm hab k, add_comm]
  dsimp only [Multiset.hsymm]
  rw [PaperLib.Multiset.hsymm_add_eq_sum_range]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [Finset.mem_range] at hℓ
  rw [PaperLib.Multiset.hsymm_singleton, hsymm_replicate_one]; congr 3; omega

/-- Corollary 3.2 (sharp general formula for all $2 \le n$ with $a < b$ in `Fin n`):
$C_2((a\,b)^{\odot k}) = \frac{1}{2}\bigl(\binom{n+k-1}{n-1} - \sum_{\ell=0}^{\lfloor k/2 \rfloor}
\binom{k - 2\ell + n - 3}{k - 2\ell}\bigr)$. -/
theorem cycleCount_permSymTensorPower_swap_two {n : ℕ} {a b : Fin n} (hab : a < b) (k : ℕ) :
    (cycleCount (permSymTensorPower (Equiv.swap a b) k) 2 : ℚ) =
      (((n + k - 1).choose (n - 1) : ℚ) -
        ∑ ℓ ∈ Finset.range (k / 2 + 1), ((k - 2 * ℓ + n - 3).choose (k - 2 * ℓ) : ℚ)) / 2 := by
  have hn1 : 1 ≤ n := by have := b.isLt; omega
  have hpart := fixCount_add_two_mul_cycleCount_two (permSymTensorPower_sq_eq_one_of_sq_eq_one
    (σ := Equiv.swap a b) (by rw [sq, Equiv.swap_mul_self]) k)
  rw [card_sym_fin_eq_choose_pred hn1, add_comm k n, fixCount_permSymTensorPower_swap hab.ne k]
    at hpart
  have hrat : ((∑ ℓ ∈ Finset.range (k / 2 + 1), (k - 2 * ℓ + n - 3).choose (k - 2 * ℓ) : ℕ) : ℚ) +
      2 * (cycleCount (permSymTensorPower (Equiv.swap a b) k) 2 : ℚ) =
        ((n + k - 1).choose (n - 1) : ℚ) := by exact_mod_cast hpart
  rw [Nat.cast_sum] at hrat; linarith

/-- Corollary 3.2 (printed lower-index $n - 3$ formula for $3 \le n$ and $a < b$ in `Fin n`):
$C_2((a\,b)^{\odot k}) = \frac{1}{2}\bigl(\binom{n+k-1}{n-1} - \sum_{\ell=0}^{\lfloor k/2 \rfloor}
\binom{k - 2\ell + n - 3}{n - 3}\bigr)$. -/
theorem cycleCount_permSymTensorPower_swap_two_of_three_le {n : ℕ} (hn : 3 ≤ n) {a b : Fin n}
    (hab : a < b) (k : ℕ) :
    (cycleCount (permSymTensorPower (Equiv.swap a b) k) 2 : ℚ) =
      (((n + k - 1).choose (n - 1) : ℚ) -
        ∑ ℓ ∈ Finset.range (k / 2 + 1), ((k - 2 * ℓ + n - 3).choose (n - 3) : ℚ)) / 2 := by
  rw [cycleCount_permSymTensorPower_swap_two hab k]; congr 2
  exact Finset.sum_congr rfl fun ℓ _ ↦ congrArg Nat.cast <| by
    rw [← Nat.choose_symm (by omega : n - 3 ≤ k - 2 * ℓ + n - 3)]; congr 1; omega

/-- Fixed-point count $f^{(\ell)}_{n, k} = \mathrm{Fix}((0\,1\,\dots\,\ell-1)^{\odot k})$. -/
def cycleFixCount (ℓ n k : ℕ) (hℓ : ℓ ≤ n) : ℕ :=
  fixCount (permSymTensorPower (initialCycle n ℓ hℓ) k)

/-- Unfolding identity for `cycleFixCount`. -/
theorem cycleFixCount_def (ℓ n k : ℕ) (hℓ : ℓ ≤ n) :
    cycleFixCount ℓ n k hℓ = fixCount (permSymTensorPower (initialCycle n ℓ hℓ) k) := by rfl

/-- At $k = 0$, $f^{(\ell)}_{n, 0} = 1$. -/
@[simp] theorem cycleFixCount_zero_right {ℓ n : ℕ} (hℓ : ℓ ≤ n) : cycleFixCount ℓ n 0 hℓ = 1 := by
  rw [cycleFixCount_def, show permSymTensorPower (initialCycle n ℓ hℓ) 0 = 1 from
    Equiv.Perm.ext fun _ ↦ Subsingleton.elim _ _, fixCount_one, card_sym_fin_eq_choose,
    Nat.choose_zero_right]

/-- Base case $k = 1$ of Thm. 3.3: $f^{(\ell)}_{n,1}=n-\ell$. -/
theorem cycleFixCount_one {ℓ n : ℕ} (hℓ1 : 1 < ℓ) (hℓ : ℓ ≤ n) : cycleFixCount ℓ n 1 hℓ = n - ℓ :=
  by rw [cycleFixCount_def, fixCount_permSymTensorPower_one, fixCount_initialCycle hℓ hℓ1]

/-- Base case $n = \ell$ of Theorem 3.3:
$f^{(\ell)}_{\ell, k} = [\ell \mid k]$. -/
theorem cycleFixCount_self {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (k : ℕ) :
    cycleFixCount ℓ ℓ k le_rfl = if ℓ ∣ k then 1 else 0 := by
  rw [cycleFixCount_def, fixCount_permSymTensorPower_eq_card_piAntidiag]
  have hconst : ∀ v : Fin ℓ → ℕ, (∀ i : Fin ℓ, v (initialCycle ℓ ℓ le_rfl i) = v i) ↔
      ∀ i : Fin ℓ, v i = v ⟨0, hℓ1⟩ := fun v ↦ ⟨fun hv ⟨m, hm⟩ ↦ by
    induction m with | zero => rfl | succ m ih =>
      have hlt : m < ℓ := by omega
      have heq : initialCycle ℓ ℓ le_rfl ⟨m, hlt⟩ = ⟨m + 1, hm⟩ := by
        ext; rw [val_initialCycle_apply_lt (n := ℓ) le_rfl hlt]; simp [show m + 1 ≠ ℓ by omega]
      rw [← heq, hv ⟨m, hlt⟩, ih hlt], fun hv i ↦ (hv _).trans (hv i).symm⟩
  by_cases hdvd : ℓ ∣ k
  · obtain ⟨q, rfl⟩ := hdvd; rw [ite_eq_left ⟨q, rfl⟩]
    rw [show ((Finset.piAntidiag (Finset.univ : Finset (Fin ℓ)) (ℓ * q)).filter
        fun v ↦ ∀ i : Fin ℓ, v (initialCycle ℓ ℓ le_rfl i) = v i) = {fun _ : Fin ℓ ↦ q} by
      ext v; simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_singleton, hconst]
      refine ⟨fun ⟨⟨hsum, _⟩, hv0⟩ ↦ funext fun i ↦ ?_, fun hv ↦ ?_⟩
      · rw [Finset.sum_congr rfl fun j _ ↦ hv0 j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul] at hsum
        rw [hv0 i, Nat.eq_of_mul_eq_mul_left hℓ1 hsum]
      · subst hv; exact ⟨⟨by simp, fun i _ ↦ Finset.mem_univ i⟩, fun _ ↦ rfl⟩,
      Finset.card_singleton]
  · rw [ite_eq_right hdvd, Finset.card_eq_zero]; ext v
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.notMem_empty, iff_false, hconst,
      not_and]
    intro ⟨hsum, _⟩ hv0; refine hdvd ⟨v ⟨0, hℓ1⟩, ?_⟩
    rw [← hsum, Finset.sum_congr rfl fun i _ ↦ hv0 i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]

private theorem initialCycle_castSucc {ℓ m : ℕ} (hℓ : ℓ ≤ m) (i : Fin m) :
    initialCycle (m + 1) ℓ (Nat.le_succ_of_le hℓ) i.castSucc = (initialCycle m ℓ hℓ i).castSucc :=
  by
  by_cases hi : i.val < ℓ
  · ext; rw [val_initialCycle_apply_lt _ (by simpa using hi), Fin.val_castSucc, Fin.val_castSucc,
      val_initialCycle_apply_lt hℓ hi]
  · push Not at hi; rw [initialCycle_apply_ge _ (by simpa using hi), initialCycle_apply_ge hℓ hi]

/-- Recursive step of Theorem 3.3: for $\ell < n$ and $1 \le k$,
$f^{(\ell)}_{n, k} = f^{(\ell)}_{n-1, k} + f^{(\ell)}_{n, k-1}$. -/
theorem cycleFixCount_succ_step {ℓ n k : ℕ} (hℓn : ℓ < n) (hk : 1 ≤ k) :
    cycleFixCount ℓ n k hℓn.le =
      cycleFixCount ℓ (n - 1) k (by omega) + cycleFixCount ℓ n (k - 1) hℓn.le := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hℓm : ℓ ≤ m := Nat.lt_succ_iff.mp hℓn; simp only [Nat.add_sub_cancel]
  have hlast : initialCycle (m + 1) ℓ hℓn.le (Fin.last m) = Fin.last m :=
    initialCycle_apply_ge hℓn.le (by simpa using hℓm)
  have hcast := initialCycle_castSucc hℓm
  have hupd_sum : ∀ (f : Fin (m + 1) → ℕ) (c : ℕ),
      ∑ x, Function.update f (Fin.last m) c x = (∑ i : Fin m, f i.castSucc) + c := fun f c ↦ by
    rw [Fin.sum_univ_castSucc, Function.update_self,
      Finset.sum_congr rfl fun i _ ↦ Function.update_of_ne (Fin.castSucc_ne_last i) _ _]
  have hupd : ∀ (f : Fin (m + 1) → ℕ) (c : ℕ),
      (∀ x, f (initialCycle (m + 1) ℓ hℓn.le x) = f x) →
      ∀ x, Function.update f (Fin.last m) c (initialCycle (m + 1) ℓ hℓn.le x) =
        Function.update f (Fin.last m) c x := fun f c hf x ↦ by
    by_cases hx : x = Fin.last m; · rw [hx, hlast]
    rw [Function.update_of_ne (fun h ↦ hx ((initialCycle (m + 1) ℓ hℓn.le).injective
      (h.trans hlast.symm))), Function.update_of_ne hx, hf x]
  simp only [cycleFixCount_def, fixCount_permSymTensorPower_eq_card_piAntidiag]
  rw [← Finset.card_filter_add_card_filter_not (p := fun v : Fin (m + 1) → ℕ ↦ v (Fin.last m) = 0)]
  congr 1
  · refine Finset.card_bij (fun v _ (i : Fin m) ↦ v i.castSucc) ?_
      (fun v₁ hv₁ v₂ hv₂ h ↦ funext (Fin.lastCases
        ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm) (congrFun h))) ?_
    · intro v hv; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_piAntidiag] at hv
      have hs := hv.1.1.1; rw [Fin.sum_univ_castSucc, hv.2, add_zero] at hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨hs, fun i _ ↦ Finset.mem_univ i⟩,
        fun i ↦ by have hvi := hv.1.2 i.castSucc; rwa [hcast i] at hvi⟩
    · intro w hw; rw [Finset.mem_filter, Finset.mem_piAntidiag] at hw
      refine ⟨Fin.lastCases 0 w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_piAntidiag.mpr ⟨by rw [Fin.sum_univ_castSucc]; simp [hw.1.1],
          fun u _ ↦ Finset.mem_univ u⟩, ?_⟩, by simp⟩, funext fun _ ↦ by simp⟩
      exact Fin.lastCases (by rw [hlast]) (fun i ↦ by rw [hcast i]; simpa using hw.2 i)
  · refine Finset.card_bij (fun v _ ↦ Function.update v (Fin.last m) (v (Fin.last m) - 1)) ?_ ?_ ?_
    · intro v hv; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_piAntidiag] at hv
      have := Nat.pos_of_ne_zero hv.2; have hs := hv.1.1.1; rw [Fin.sum_univ_castSucc] at hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr
        ⟨by rw [hupd_sum]; omega, fun u _ ↦ Finset.mem_univ u⟩, hupd v _ hv.1.2⟩
    · intro v₁ hv₁ v₂ hv₂ h
      have := Nat.pos_of_ne_zero (Finset.mem_filter.mp hv₁).2
      have := Nat.pos_of_ne_zero (Finset.mem_filter.mp hv₂).2
      ext x; by_cases hx : x = Fin.last m
      · subst hx; have hl := congrFun h (Fin.last m); simp only [Function.update_self] at hl; omega
      · simpa only [Function.update_of_ne hx] using congrFun h x
    · intro u hu; rw [Finset.mem_filter, Finset.mem_piAntidiag] at hu
      have hs := hu.1.1; rw [Fin.sum_univ_castSucc] at hs
      exact ⟨Function.update u (Fin.last m) (u (Fin.last m) + 1), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr
          ⟨by rw [hupd_sum]; omega, fun x _ ↦ Finset.mem_univ x⟩, hupd u _ hu.2⟩,
          by rw [Function.update_self]; exact Nat.succ_ne_zero _⟩,
        funext fun x ↦ by by_cases hx : x = Fin.last m <;> simp [hx]⟩

/-- Theorem 3.3: unified 4-branch recursion for
$f^{(\ell)}_{n, k}$ when $1 < \ell \le n$ and $1 \le k$. -/
theorem cycleFixCount_rec {ℓ n k : ℕ} (hℓ1 : 1 < ℓ) (hℓ : ℓ ≤ n) (hk : 1 ≤ k) :
    cycleFixCount ℓ n k hℓ = if k = 1 then n - ℓ else if hne : n = ℓ then
      (if ℓ ∣ k then 1 else 0) else
      cycleFixCount ℓ (n - 1) k (by omega) + cycleFixCount ℓ n (k - 1) hℓ := by
  by_cases hk1 : k = 1; · subst hk1; rw [ite_eq_left rfl, cycleFixCount_one hℓ1 hℓ]
  rw [ite_eq_right hk1]
  by_cases hne : n = ℓ; · subst hne; rw [dite_eq_left rfl]; exact cycleFixCount_self (by omega) k
  rw [dite_eq_right hne]; exact cycleFixCount_succ_step (by omega) hk

/-- Conjugacy reduction for $\ell$-cycles: $\mathrm{Fix}(\sigma^{\odot k}) = f^{(\ell)}_{n,k}$. -/
theorem fixCount_permSymTensorPower_eq_cycleFixCount_of_isCycle {n ℓ : ℕ} (hℓ : ℓ ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ.IsCycle) (hcard : σ.support.card = ℓ) (k : ℕ) :
    fixCount (permSymTensorPower σ k) = cycleFixCount ℓ n k hℓ :=
  fixCount_permSymTensorPower_eq_initialCycle_of_isCycle hℓ hσ hcard k

/-- Example 3.4 (`main.tex`, line 345): for $3 \le n$, $f^{(3)}_{n, 2} = \binom{n - 2}{2}$. -/
theorem cycleFixCount_three_two {n : ℕ} (hn : 3 ≤ n) : cycleFixCount 3 n 2 hn = (n - 2).choose 2 :=
  by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  induction m with
  | zero => exact (cycleFixCount_self (by decide) 2).trans (by decide)
  | succ m ih =>
    have hstep := cycleFixCount_succ_step (ℓ := 3) (n := m + 1 + 3) (by omega) (by decide : 1 ≤ 2)
    rw [show cycleFixCount 3 (m + 1 + 3) 2 hn =
      cycleFixCount 3 (m + 3) 2 (by omega) + cycleFixCount 3 (m + 1 + 3) 1 hn by
        simpa only [show m + 1 + 3 - 1 = m + 3 by omega] using hstep,
      ih (by omega), cycleFixCount_one (by decide) hn, show m + 3 - 2 = m + 1 by omega,
      show m + 1 + 3 - 3 = m + 1 by omega, show m + 1 + 3 - 2 = m + 2 by omega,
      Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm]

/-- Example 3.4 concrete values (`main.tex`, lines 341–344):
$f^{(3)}_{3,2} = 0$, $f^{(3)}_{4,2} = 1$, $f^{(3)}_{5,2} = 3$, and $f^{(3)}_{6,2} = 6$. -/
theorem cycleFixCount_three_two_examples :
    cycleFixCount 3 3 2 le_rfl = 0 ∧ cycleFixCount 3 4 2 (by decide) = 1 ∧
      cycleFixCount 3 5 2 (by decide) = 3 ∧ cycleFixCount 3 6 2 (by decide) = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [cycleFixCount_three_two] <;> decide

end Papers.arxiv_2605_27214
