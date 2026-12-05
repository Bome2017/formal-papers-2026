module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, Xiangneng Zeng, "Inverse
   Zero-Sum Problems of Erdős--Ginzburg--Ziv constant: Property C and Property D conjectures",
   arXiv:2610.25271, https://arxiv.org/abs/2610.25271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25271.Defs

/-!
# Binary-Coordinate Bounds, Parity Obstructions, Rank Lifting, and Power-of-Two Exponents

This module establishes the binary-coordinate zero-sum constancy lemmas, Harborth's cube lower
bounds for $\mathsf{s}(C_n^r)$ and $\eta(C_n^r)$, the even-exponent parity obstructions forcing
equality in Harborth's bounds under Property D and Property C, the rank-lifting construction from
$C_n^d$ to $C_n^r$ ($r \ge d$), and the complete inductive evaluation of $\mathsf{s}(C_n^r)$,
$\eta(C_n^r)$, Property D, and Property C for prime-power exponents $n = 2^a$ ($a \ge 1$) under
standard Lean axioms for `arXiv:2610.25271` (*Inverse Zero-Sum Problems of Erdős--Ginzburg--Ziv
constant: Property C and Property D conjectures*, by Guoqing Wang and Xiangneng Zeng).

## Main declarations

* `Papers.arxiv_2610_25271.forall_eq_zero_or_forall_eq_one_of_binary_zero_sum`,
  `Papers.arxiv_2610_25271.eq_of_mem_of_binary_zero_sum`,
  `Papers.arxiv_2610_25271.forall_eq_zero_of_lt_of_binary_zero_sum`,
  `Papers.arxiv_2610_25271.zero_mem_of_short_binary_zero_sum`: constancy of $n$-term binary
  zero-sum sequences in `ZMod n` and vanishing of short (`< n`-term) binary zero-sum sequences in
  `Fin r → ZMod n`.
* `Papers.arxiv_2610_25271.two_pow_mul_pred_add_one_le_egzConstant`,
  `Papers.arxiv_2610_25271.two_pow_pred_mul_pred_add_one_le_etaConstant`: Harborth's classical
  cube lower bounds $\mathsf{s}(C_n^r) \ge 2^r(n - 1) + 1$ and
  $\eta(C_n^r) \ge (2^r - 1)(n - 1) + 1$.
* `Papers.arxiv_2610_25271.egzConstant_eq_of_hasPropertyD`,
  `Papers.arxiv_2610_25271.etaConstant_eq_of_hasPropertyC`: even-exponent parity obstructions
  proving $\mathsf{s}(C_n^r) = 2^r(n - 1) + 1$ from Property D and
  $\eta(C_n^r) = (2^r - 1)(n - 1) + 1$ from Property C.
* `Papers.arxiv_2610_25271.rankLiftSeq`,
  `Papers.arxiv_2610_25271.card_rankLiftSeq`,
  `Papers.arxiv_2610_25271.not_hasZeroSumSubseq_rankLiftSeq`,
  `Papers.arxiv_2610_25271.exists_mem_seqMult_rankLiftSeq`,
  `Papers.arxiv_2610_25271.exists_seq_card_two_pow_mul_of_not_hasZeroSumSubseq`: rank-lifting
  sequence construction over $C_n^d \times \{0, 1\}^{r - d}$ preserving avoidance of $n$-term zero
  sums and occurring multiplicities.
* `Papers.arxiv_2610_25271.egzConstant_and_hasPropertyD_of_eq_two_pow`,
  `Papers.arxiv_2610_25271.etaConstant_and_hasPropertyC_of_eq_two_pow`: inductive evaluation of
  $\mathsf{s}(C_{2^a}^r) = 2^r(2^a - 1) + 1$, $\eta(C_{2^a}^r) = (2^r - 1)(2^a - 1) + 1$,
  Property D, and Property C for all $r \ge 1$ and $a \ge 1$.

## Source correspondence

* Equation (1) (, lines 180--184, 268--272, 495--500):
  `forall_eq_zero_or_forall_eq_one_of_binary_zero_sum`,
  `forall_eq_zero_of_lt_of_binary_zero_sum`,
  `two_pow_mul_pred_add_one_le_egzConstant`,
  `two_pow_pred_mul_pred_add_one_le_etaConstant`.
* Lemma 3.1 (, lines 253--273): `egzConstant_eq_of_hasPropertyD`.
* Corollary 3.6 parity step (, lines 502--507): `etaConstant_eq_of_hasPropertyC`.
* Lemma 3.2 (, lines 275--288): `rankLiftSeq`, `card_rankLiftSeq`,
  `not_hasZeroSumSubseq_rankLiftSeq`, `exists_mem_seqMult_rankLiftSeq`,
  `exists_seq_card_two_pow_mul_of_not_hasZeroSumSubseq`.
* Proposition 3.3 (, lines 296--300) and Corollary 3.6 power-of-two case
  (lines 509--516): `egzConstant_and_hasPropertyD_of_eq_two_pow`, `egzConstant_of_eq_two_pow`,
  `hasPropertyD_of_eq_two_pow`, `etaConstant_and_hasPropertyC_of_eq_two_pow`,
  `etaConstant_of_eq_two_pow`, `hasPropertyC_of_eq_two_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25271

/-! ### Binary-coordinate constancy and Harborth's cube lower bounds -/

private lemma sum_le_card_of_forall_le_one {M : Multiset ℕ} (hM : ∀ m ∈ M, m ≤ 1) :
    M.sum ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha : a ≤ 1 := hM a (Multiset.mem_cons_self a M)
    have hih := ih fun m hm ↦ hM m (Multiset.mem_cons_of_mem hm)
    simp only [Multiset.sum_cons, Multiset.card_cons]
    omega

private lemma val_le_one_of_eq_zero_or_eq_one {n : ℕ} (hn : 2 ≤ n) {x : ZMod n}
    (hx : x = 0 ∨ x = 1) : x.val ≤ 1 := by
  have : Fact (1 < n) := ⟨hn⟩
  rcases hx with rfl | rfl <;> simp [ZMod.val_one]

private lemma dvd_sum_map_val_of_sum_eq_zero {n : ℕ} (hn : 2 ≤ n) {W : Multiset (ZMod n)}
    (hsum : W.sum = 0) : n ∣ (W.map ZMod.val).sum := by
  have : NeZero n := ⟨by omega⟩
  rw [← ZMod.natCast_eq_zero_iff]
  have hcast : (((W.map ZMod.val).sum : ℕ) : ZMod n) =
      ((W.map ZMod.val).map (Nat.cast : ℕ → ZMod n)).sum :=
    map_multiset_sum (Nat.castAddMonoidHom (ZMod n)) (W.map ZMod.val)
  rw [hcast, Multiset.map_map]
  have hid : (Nat.cast (R := ZMod n) ∘ ZMod.val) = id := by
    ext x
    exact ZMod.natCast_zmod_val x
  simpa [hid] using hsum

/-- In `ZMod n` (`n ≥ 2`), if an $n$-term sequence `W` has sum `0` and all of its entries lie in
`{0, 1}`, then either every entry of `W` is `0` or every entry of `W` is `1`. -/
theorem forall_eq_zero_or_forall_eq_one_of_binary_zero_sum {n : ℕ} (hn : 2 ≤ n)
    {W : Multiset (ZMod n)} (hcard : W.card = n) (hsum : W.sum = 0)
    (hbin : ∀ x ∈ W, x = 0 ∨ x = 1) :
    (∀ x ∈ W, x = 0) ∨ (∀ x ∈ W, x = 1) := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  have hdvd : n ∣ (W.map ZMod.val).sum := dvd_sum_map_val_of_sum_eq_zero hn hsum
  have hle_one : ∀ m ∈ W.map ZMod.val, m ≤ 1 := by
    intro m hm
    rcases Multiset.mem_map.mp hm with ⟨x, hx, rfl⟩
    exact val_le_one_of_eq_zero_or_eq_one hn (hbin x hx)
  have hsum_le : (W.map ZMod.val).sum ≤ n := by
    calc
      (W.map ZMod.val).sum ≤ (W.map ZMod.val).card := sum_le_card_of_forall_le_one hle_one
      _ = n := by simp [hcard]
  by_cases hzero : (W.map ZMod.val).sum = 0
  · left
    intro x hx
    have hval0 : x.val = 0 :=
      Multiset.sum_eq_zero_iff.mp hzero x.val (Multiset.mem_map_of_mem ZMod.val hx)
    rw [← ZMod.natCast_zmod_val x, hval0, Nat.cast_zero]
  · right
    have heq : (W.map ZMod.val).sum = n :=
      le_antisymm hsum_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hzero) hdvd)
    intro x hx
    rcases hbin x hx with hx0 | hx1
    · exfalso
      rcases Multiset.exists_cons_of_mem hx with ⟨W', hW'⟩
      have hle_W' : ∀ m ∈ W'.map ZMod.val, m ≤ 1 := fun m hm ↦
        hle_one m (by rw [hW', Multiset.map_cons]; exact Multiset.mem_cons_of_mem hm)
      have hcard_W' : (W'.map ZMod.val).card = n - 1 := by
        have hc : W.card = W'.card + 1 := by simp [hW']
        simp only [Multiset.card_map]
        omega
      have hsum_W' : (W.map ZMod.val).sum ≤ n - 1 := by
        rw [hW', Multiset.map_cons, Multiset.sum_cons, hx0, ZMod.val_zero, zero_add]
        exact (sum_le_card_of_forall_le_one hle_W').trans hcard_W'.le
      omega
    · exact hx1

/-- Any two entries of an $n$-term zero-sum sequence in `ZMod n` (`n ≥ 2`) with entries in `{0, 1}`
are equal. -/
theorem eq_of_mem_of_binary_zero_sum {n : ℕ} (hn : 2 ≤ n) {W : Multiset (ZMod n)}
    (hcard : W.card = n) (hsum : W.sum = 0) (hbin : ∀ x ∈ W, x = 0 ∨ x = 1)
    {x y : ZMod n} (hx : x ∈ W) (hy : y ∈ W) : x = y := by
  rcases forall_eq_zero_or_forall_eq_one_of_binary_zero_sum hn hcard hsum hbin with h0 | h1
  · rw [h0 x hx, h0 y hy]
  · rw [h1 x hx, h1 y hy]

/-- Any two vectors in an $n$-term zero-sum sequence over `Fin r → ZMod n` (`n ≥ 2`) with `{0, 1}`
coordinates coincide. -/
theorem eq_of_mem_of_pi_binary_zero_sum {n r : ℕ} (hn : 2 ≤ n)
    {W : Multiset (Fin r → ZMod n)} (hcard : W.card = n) (hsum : W.sum = 0)
    (hbin : ∀ v ∈ W, ∀ i, v i = 0 ∨ v i = 1)
    {v w : Fin r → ZMod n} (hv : v ∈ W) (hw : w ∈ W) : v = w := by
  ext i
  let πi : (Fin r → ZMod n) →+ ZMod n := Pi.evalAddMonoidHom (fun _ ↦ ZMod n) i
  have hcardi : (W.map πi).card = n := by simp [hcard]
  have hsumi : (W.map πi).sum = 0 := by rw [← map_multiset_sum πi, hsum, map_zero]
  have hbini : ∀ x ∈ W.map πi, x = 0 ∨ x = 1 := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
    exact hbin u hu i
  exact eq_of_mem_of_binary_zero_sum hn hcardi hsumi hbini
    (Multiset.mem_map_of_mem πi hv) (Multiset.mem_map_of_mem πi hw)

/-- Over `Fin r → ZMod n` (`n ≥ 2`), every zero-sum sequence of length strictly less than `n` with
`{0, 1}` coordinates consists solely of zero vectors. -/
theorem forall_eq_zero_of_lt_of_binary_zero_sum {n r : ℕ} (hn : 2 ≤ n)
    {W : Multiset (Fin r → ZMod n)} (hlt : W.card < n) (hsum : W.sum = 0)
    (hbin : ∀ v ∈ W, ∀ i, v i = 0 ∨ v i = 1) :
    ∀ v ∈ W, v = 0 := by
  have : NeZero n := ⟨by omega⟩
  intro v hv
  ext i
  let πi : (Fin r → ZMod n) →+ ZMod n := Pi.evalAddMonoidHom (fun _ ↦ ZMod n) i
  have hsumi : (W.map πi).sum = 0 := by rw [← map_multiset_sum πi, hsum, map_zero]
  have hdvd : n ∣ ((W.map πi).map ZMod.val).sum := dvd_sum_map_val_of_sum_eq_zero hn hsumi
  have hle_one : ∀ m ∈ (W.map πi).map ZMod.val, m ≤ 1 := by
    intro m hm
    rcases Multiset.mem_map.mp hm with ⟨x, hx, rfl⟩
    rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
    exact val_le_one_of_eq_zero_or_eq_one hn (hbin u hu i)
  have hsum_lt : ((W.map πi).map ZMod.val).sum < n := by
    calc
      ((W.map πi).map ZMod.val).sum ≤ ((W.map πi).map ZMod.val).card :=
        sum_le_card_of_forall_le_one hle_one
      _ = W.card := by simp
      _ < n := hlt
  have hzero : ((W.map πi).map ZMod.val).sum = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsum_lt
  have hmem : (v i).val ∈ (W.map πi).map ZMod.val :=
    Multiset.mem_map_of_mem ZMod.val (Multiset.mem_map_of_mem πi hv)
  have hval0 : (v i).val = 0 := Multiset.sum_eq_zero_iff.mp hzero (v i).val hmem
  change v i = 0
  rw [← ZMod.natCast_zmod_val (v i), hval0, Nat.cast_zero]

/-- Any nonempty zero-sum sequence of length strictly less than `n` (`n ≥ 2`) over
`Fin r → ZMod n` with `{0, 1}` coordinates must contain `0`. -/
theorem zero_mem_of_short_binary_zero_sum {n r : ℕ} (hn : 2 ≤ n)
    {W : Multiset (Fin r → ZMod n)} (hpos : 1 ≤ W.card) (hlt : W.card < n)
    (hsum : W.sum = 0) (hbin : ∀ v ∈ W, ∀ i, v i = 0 ∨ v i = 1) :
    (0 : Fin r → ZMod n) ∈ W := by
  have hne : W ≠ 0 := by
    intro h0
    simp [h0] at hpos
  obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero hne
  rwa [forall_eq_zero_of_lt_of_binary_zero_sum hn hlt hsum hbin v hv] at hv

private def cubeVec (n r : ℕ) (ε : Fin r → Bool) : Fin r → ZMod n :=
  fun i ↦ if ε i then 1 else 0

private lemma cubeVec_injective {n r : ℕ} (hn : 2 ≤ n) : Function.Injective (cubeVec n r) := by
  have : Fact (1 < n) := ⟨hn⟩
  intro ε₁ ε₂ h
  ext i
  have hi := congr_fun h i
  simp only [cubeVec] at hi
  cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> simp [h1, h2] at hi ⊢

private lemma cubeVec_binary (n r : ℕ) (ε : Fin r → Bool) (i : Fin r) :
    cubeVec n r ε i = 0 ∨ cubeVec n r ε i = 1 := by
  simp only [cubeVec]
  cases ε i <;> simp

private lemma not_hasZeroSumSubseq_harborth_cube {n r : ℕ} (hn : 2 ≤ n) :
    ¬ HasZeroSumSubseq n
      ((n - 1) • (Finset.univ : Finset (Fin r → Bool)).val.map (cubeVec n r)) := by
  let C : Multiset (Fin r → ZMod n) :=
    (Finset.univ : Finset (Fin r → Bool)).val.map (cubeVec n r)
  have hCnd : C.Nodup := Finset.univ.nodup.map (cubeVec_injective hn)
  rw [hasZeroSumSubseq_iff]
  rintro ⟨W, hWle, hWcard, hWsum⟩
  have hWne : W ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hWcard
    omega
  obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero hWne
  have hbin : ∀ w ∈ W, ∀ i, w i = 0 ∨ w i = 1 := by
    intro w hw i
    have hwC : w ∈ C := (Multiset.mem_nsmul.mp (Multiset.mem_of_le hWle hw)).2
    rcases Multiset.mem_map.mp hwC with ⟨ε, -, rfl⟩
    exact cubeVec_binary n r ε i
  have hWeq : W = Multiset.replicate n v :=
    Multiset.eq_replicate.mpr
      ⟨hWcard, fun w hw ↦ eq_of_mem_of_pi_binary_zero_sum hn hWcard hWsum hbin hw hv⟩
  rw [hWeq] at hWle
  have hmult : n ≤ seqMult v ((n - 1) • C) := replicate_le_iff_le_seqMult.mp hWle
  have hle1 : seqMult v C ≤ 1 := nodup_iff_seqMult_le_one.mp hCnd v
  rw [seqMult_nsmul] at hmult
  have hbound : (n - 1) * seqMult v C ≤ (n - 1) * 1 := Nat.mul_le_mul_left (n - 1) hle1
  omega

/-- Harborth's lower bound $\mathsf{s}(C_n^r) \ge 2^r(n - 1) + 1$ for every `n ≥ 2` and `r ≥ 1`,
proved by repeating each vector of `{0, 1}^r` `n - 1` times. -/
theorem two_pow_mul_pred_add_one_le_egzConstant {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    2 ^ r * (n - 1) + 1 ≤ egzConstant (Fin r → ZMod n) := by
  have hlt : 2 ^ r * (n - 1) < egzConstant (Fin r → ZMod n) := by
    rw [lt_egzConstant_pi_zmod_iff (by omega) hr]
    refine ⟨(n - 1) • (Finset.univ : Finset (Fin r → Bool)).val.map (cubeVec n r), ?_,
      not_hasZeroSumSubseq_harborth_cube hn⟩
    simp [Nat.mul_comm]
  omega

/-- Harborth's lower bound $\eta(C_n^r) \ge (2^r - 1)(n - 1) + 1$ for every `n ≥ 2` and `r ≥ 1`,
proved by repeating each nonzero vector of `{0, 1}^r` `n - 1` times. -/
theorem two_pow_pred_mul_pred_add_one_le_etaConstant {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (2 ^ r - 1) * (n - 1) + 1 ≤ etaConstant (Fin r → ZMod n) := by
  have hlt : (2 ^ r - 1) * (n - 1) < etaConstant (Fin r → ZMod n) := by
    rw [lt_etaConstant_pi_zmod_iff (by omega) hr]
    let ε₀ : Fin r → Bool := fun _ ↦ false
    let s : Finset (Fin r → Bool) := Finset.univ.erase ε₀
    let C₀ : Multiset (Fin r → ZMod n) := s.val.map (cubeVec n r)
    refine ⟨(n - 1) • C₀, ?_, ?_⟩
    · have hs : s.card = 2 ^ r - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ ε₀)]
        simp
      simp [C₀, hs, Nat.mul_comm]
    · rintro ⟨W, hWle, h1, hWn, hWsum⟩
      have hbin : ∀ w ∈ W, ∀ i, w i = 0 ∨ w i = 1 := by
        intro w hw i
        have hwC : w ∈ C₀ := (Multiset.mem_nsmul.mp (Multiset.mem_of_le hWle hw)).2
        rcases Multiset.mem_map.mp hwC with ⟨ε, -, rfl⟩
        exact cubeVec_binary n r ε i
      rcases lt_or_eq_of_le hWn with hlt_n | hWcard_eq
      · have h0W : (0 : Fin r → ZMod n) ∈ W :=
          zero_mem_of_short_binary_zero_sum hn h1 hlt_n hWsum hbin
        have h0C : (0 : Fin r → ZMod n) ∈ C₀ :=
          (Multiset.mem_nsmul.mp (Multiset.mem_of_le hWle h0W)).2
        rcases Multiset.mem_map.mp h0C with ⟨ε, hεs, hε0⟩
        have hε_eq : ε = ε₀ :=
          cubeVec_injective hn (hε0.trans (by ext i; simp [cubeVec, ε₀]))
        exact (Finset.mem_erase.mp hεs).1 hε_eq
      · have hC_le : C₀ ≤ (Finset.univ : Finset (Fin r → Bool)).val.map (cubeVec n r) :=
          Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.erase_subset ε₀ Finset.univ))
        have hnsmul_le : (n - 1) • C₀ ≤
            (n - 1) • (Finset.univ : Finset (Fin r → Bool)).val.map (cubeVec n r) := by
          rw [le_iff_forall_seqMult_le]
          intro g
          rw [seqMult_nsmul, seqMult_nsmul]
          exact Nat.mul_le_mul_left (n - 1) (seqMult_le_of_le g hC_le)
        exact not_hasZeroSumSubseq_harborth_cube hn
          (hasZeroSumSubseq_iff.mpr ⟨W, hWle.trans hnsmul_le, hWcard_eq, hWsum⟩)
  omega

/-! ### Parity obstructions at even exponent -/

private lemma zmod_two_add_self (z : ZMod 2) : z + z = 0 := by
  revert z
  decide

private def evenModTwoHom {n : ℕ} (r : ℕ) (hdvd : 2 ∣ n) :
    (Fin r → ZMod n) →+ (Fin r → ZMod 2) where
  toFun x i := ZMod.castHom hdvd (ZMod 2) (x i)
  map_zero' := by ext i; exact map_zero (ZMod.castHom hdvd (ZMod 2))
  map_add' x y := by ext i; exact map_add (ZMod.castHom hdvd (ZMod 2)) (x i) (y i)

private lemma half_nsmul_add_eq_zero_of_evenModTwoHom_eq {n r : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {u v : Fin r → ZMod n}
    (hπ : evenModTwoHom r (even_iff_two_dvd.mp heven) u =
      evenModTwoHom r (even_iff_two_dvd.mp heven) v) :
    (n / 2) • u + (n / 2) • v = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hdvd : 2 ∣ n := even_iff_two_dvd.mp heven
  rw [← nsmul_add]
  ext i
  have hi : ZMod.castHom hdvd (ZMod 2) (u i) = ZMod.castHom hdvd (ZMod 2) (v i) :=
    congr_fun hπ i
  have hsum2 : ZMod.castHom hdvd (ZMod 2) (u i + v i) = 0 := by
    rw [map_add, hi]
    exact zmod_two_add_self _
  let w : ZMod n := u i + v i
  have hw_cast : (w.val : ZMod 2) = 0 := by
    have h1 : ZMod.castHom hdvd (ZMod 2) (w.val : ZMod n) = (w.val : ZMod 2) :=
      map_natCast (ZMod.castHom hdvd (ZMod 2)) w.val
    rw [ZMod.natCast_zmod_val w, hsum2] at h1
    exact h1.symm
  rcases (ZMod.natCast_eq_zero_iff w.val 2).mp hw_cast with ⟨q, hq⟩
  have hn_eq : (n / 2) * 2 = n := Nat.div_mul_cancel hdvd
  change (n / 2) • w = 0
  rw [← ZMod.natCast_zmod_val w, hq, nsmul_eq_mul, ← Nat.cast_mul]
  have hmul : (n / 2) * (2 * q) = n * q := by
    rw [← Nat.mul_assoc, hn_eq]
  rw [hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private lemma card_le_two_pow_of_nodup_of_not_hasZeroSumSubseq {n r : ℕ} (hn : 2 ≤ n)
    (heven : Even n) {U : Multiset (Fin r → ZMod n)} (hnd : U.Nodup)
    (hnot : ¬ HasZeroSumSubseq n ((n - 1) • U)) :
    U.card ≤ 2 ^ r := by
  let π := evenModTwoHom r (even_iff_two_dvd.mp heven)
  have hmap_nd : (U.map π).Nodup := by
    refine hnd.map_on fun u hu v hv hπ ↦ ?_
    by_contra hne
    let W : Multiset (Fin r → ZMod n) :=
      Multiset.replicate (n / 2) u + Multiset.replicate (n / 2) v
    have hdvd : 2 ∣ n := even_iff_two_dvd.mp heven
    have hWcard : W.card = n := by
      simp only [W, Multiset.card_add, Multiset.card_replicate]
      omega
    have hWsum : W.sum = 0 := by
      simp only [W, Multiset.sum_add, Multiset.sum_replicate]
      exact half_nsmul_add_eq_zero_of_evenModTwoHom_eq hn heven hπ
    have hWle : W ≤ (n - 1) • U := by
      rw [le_iff_forall_seqMult_le]
      intro g
      simp only [W, seqMult_add, seqMult_nsmul]
      by_cases hgu : g = u
      · subst hgu
        rw [seqMult_replicate_self, seqMult_replicate_of_ne hne,
          seqMult_eq_one_of_mem_of_nodup hnd hu]
        omega
      · by_cases hgv : g = v
        · subst hgv
          rw [seqMult_replicate_of_ne hgu, seqMult_replicate_self,
            seqMult_eq_one_of_mem_of_nodup hnd hv]
          omega
        · rw [seqMult_replicate_of_ne hgu, seqMult_replicate_of_ne hgv]
          omega
    exact hnot (hasZeroSumSubseq_iff.mpr ⟨W, hWle, hWcard, hWsum⟩)
  let s : Finset (Fin r → ZMod 2) := ⟨U.map π, hmap_nd⟩
  calc
    U.card = s.card := (Multiset.card_map π U).symm
    _ ≤ (Finset.univ : Finset (Fin r → ZMod 2)).card := Finset.card_le_univ s
    _ = 2 ^ r := by simp

/-- At any even exponent `n ≥ 2` and rank `r ≥ 1`, if `Fin r → ZMod n` satisfies `HasPropertyD`,
then its Erdős--Ginzburg--Ziv constant equals Harborth's bound `2 ^ r * (n - 1) + 1`. -/
theorem egzConstant_eq_of_hasPropertyD {n r : ℕ} (hn : 2 ≤ n) (heven : Even n) (hr : 1 ≤ r)
    (hD : HasPropertyD (Fin r → ZMod n)) :
    egzConstant (Fin r → ZMod n) = 2 ^ r * (n - 1) + 1 := by
  have : NeZero n := ⟨by omega⟩
  have hexp : AddMonoid.exponent (Fin r → ZMod n) = n := exponent_pi_zmod (by omega) hr
  apply le_antisymm
  · rcases exists_not_hasZeroSumSubseq_egzConstant_sub_one (Fin r → ZMod n) with
      ⟨S, hScard, hSnot⟩
    rcases hD.exists_nodup (hexp.symm ▸ hn) hScard hSnot with ⟨T, hTnd, hST⟩
    rw [hexp] at hSnot hST
    rw [hST] at hSnot
    have hTcard : T.card ≤ 2 ^ r :=
      card_le_two_pow_of_nodup_of_not_hasZeroSumSubseq hn heven hTnd hSnot
    have hScard_le : S.card ≤ 2 ^ r * (n - 1) := by
      rw [hST, Multiset.card_nsmul, Nat.mul_comm]
      exact Nat.mul_le_mul_right (n - 1) hTcard
    have hpos : 0 < egzConstant (Fin r → ZMod n) := egzConstant_pos (Fin r → ZMod n)
    omega
  · exact two_pow_mul_pred_add_one_le_egzConstant hn hr

/-- At any even exponent `n ≥ 2` and rank `r ≥ 1`, if `Fin r → ZMod n` satisfies `HasPropertyC`,
then its short zero-sum constant equals `(2 ^ r - 1) * (n - 1) + 1`. -/
theorem etaConstant_eq_of_hasPropertyC {n r : ℕ} (hn : 2 ≤ n) (heven : Even n) (hr : 1 ≤ r)
    (hC : HasPropertyC (Fin r → ZMod n)) :
    etaConstant (Fin r → ZMod n) = (2 ^ r - 1) * (n - 1) + 1 := by
  have : NeZero n := ⟨by omega⟩
  have hexp : AddMonoid.exponent (Fin r → ZMod n) = n := exponent_pi_zmod (by omega) hr
  apply le_antisymm
  · rcases exists_not_hasShortZeroSumSubseq_etaConstant_sub_one (Fin r → ZMod n) with
      ⟨S, hScard, hSnot⟩
    rcases hC.exists_nodup_and_zero_notMem (hexp.symm ▸ hn) hScard hSnot with
      ⟨T, hTnd, h0notT, hST⟩
    rw [hexp] at hST
    let U : Multiset (Fin r → ZMod n) := 0 ::ₘ T
    have hUnd : U.Nodup := Multiset.nodup_cons.mpr ⟨h0notT, hTnd⟩
    have hUnsmul : (n - 1) • U = S + Multiset.replicate (n - 1) 0 := by
      have hU_eq : U = T + {0} := by
        change 0 ::ₘ T = T + {0}
        rw [← Multiset.singleton_add, add_comm]
      rw [hU_eq, smul_add, ← hST, Multiset.nsmul_singleton]
    have hUnot : ¬ HasZeroSumSubseq n ((n - 1) • U) := by
      have hpad := hasZeroSumSubseq_exponent_add_replicate_zero_iff (G := Fin r → ZMod n) S
      rw [hexp] at hpad
      rw [hUnsmul, hpad]
      exact hSnot
    have hUcard : U.card ≤ 2 ^ r :=
      card_le_two_pow_of_nodup_of_not_hasZeroSumSubseq hn heven hUnd hUnot
    have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hTcard : T.card ≤ 2 ^ r - 1 := by
      have hc : U.card = T.card + 1 := Multiset.card_cons 0 T
      omega
    have hScard_le : S.card ≤ (2 ^ r - 1) * (n - 1) := by
      rw [hST, Multiset.card_nsmul, Nat.mul_comm]
      exact Nat.mul_le_mul_right (n - 1) hTcard
    have hpos : 0 < etaConstant (Fin r → ZMod n) := etaConstant_pos (Fin r → ZMod n)
    omega
  · exact two_pow_pred_mul_pred_add_one_le_etaConstant hn hr

/-! ### Rank-lifting construction and multiplicity preservation -/

private def rankLiftVec {n d r : ℕ} (hr : d ≤ r) (ε : Fin (r - d) → Bool)
    (x : Fin d → ZMod n) : Fin r → ZMod n :=
  fun i ↦
    if hi : (i : ℕ) < d then x ⟨i, hi⟩
    else if ε ⟨(i : ℕ) - d, by omega⟩ then 1 else 0

/-- Given `d ≤ r` and a sequence `S` over `Fin d → ZMod n`, `rankLiftSeq hr S` is the sequence over
`Fin r → ZMod n` formed by concatenating a copy of `S` in $C_n^d \times \{\varepsilon\}$ for each
binary suffix $\varepsilon \in \{0, 1\}^{r - d}$. -/
def rankLiftSeq {n d r : ℕ} (hr : d ≤ r) (S : Multiset (Fin d → ZMod n)) :
    Multiset (Fin r → ZMod n) :=
  ∑ ε : Fin (r - d) → Bool,
    S.map fun x (i : Fin r) ↦
      if hi : (i : ℕ) < d then x ⟨i, hi⟩
      else if ε ⟨(i : ℕ) - d, by omega⟩ then 1 else 0

/-- Definitional expansion of `rankLiftSeq`. -/
theorem rankLiftSeq_def {n d r : ℕ} (hr : d ≤ r) (S : Multiset (Fin d → ZMod n)) :
    rankLiftSeq hr S =
      ∑ ε : Fin (r - d) → Bool,
        S.map fun x (i : Fin r) ↦
          if hi : (i : ℕ) < d then x ⟨i, hi⟩
          else if ε ⟨(i : ℕ) - d, by omega⟩ then 1 else 0 := by rfl

private lemma rankLiftSeq_eq_sum_rankLiftVec {n d r : ℕ} (hr : d ≤ r)
    (S : Multiset (Fin d → ZMod n)) :
    rankLiftSeq hr S = ∑ ε : Fin (r - d) → Bool, S.map (rankLiftVec hr ε) := by rfl

/-- Rank-lifting the empty sequence yields the empty sequence. -/
@[simp]
theorem rankLiftSeq_zero {n d r : ℕ} (hr : d ≤ r) :
    rankLiftSeq hr (0 : Multiset (Fin d → ZMod n)) = 0 := by
  simp [rankLiftSeq_def]

private lemma card_finset_sum_multiset {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma seqMult_finset_sum {ι G : Type*} (g : G) (s : Finset ι) (f : ι → Multiset G) :
    seqMult g (∑ i ∈ s, f i) = ∑ i ∈ s, seqMult g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact seqMult_zero g
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, seqMult_add, ih]

private lemma mem_finset_sum_multiset {ι α : Type*} {s : Finset ι} {f : ι → Multiset α} {x : α} :
    x ∈ ∑ i ∈ s, f i ↔ ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Multiset.mem_add, ih, Finset.mem_insert, exists_eq_or_imp]

/-- The length of `rankLiftSeq hr S` equals `2 ^ (r - d) * S.card`. -/
@[simp]
theorem card_rankLiftSeq {n d r : ℕ} (hr : d ≤ r) (S : Multiset (Fin d → ZMod n)) :
    (rankLiftSeq hr S).card = 2 ^ (r - d) * S.card := by
  rw [rankLiftSeq_eq_sum_rankLiftVec, card_finset_sum_multiset]
  simp

private def firstCoordsProj {n d r : ℕ} (hr : d ≤ r) :
    (Fin r → ZMod n) →+ (Fin d → ZMod n) where
  toFun y j := y ⟨j.1, j.2.trans_le hr⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma firstCoordsProj_rankLiftVec {n d r : ℕ} (hr : d ≤ r)
    (ε : Fin (r - d) → Bool) (x : Fin d → ZMod n) :
    firstCoordsProj hr (rankLiftVec hr ε x) = x := by
  ext j
  simp [firstCoordsProj, rankLiftVec, j.2]

private lemma rankLiftVec_injective {n d r : ℕ} (hr : d ≤ r) (ε : Fin (r - d) → Bool) :
    Function.Injective (rankLiftVec hr ε (n := n)) :=
  Function.LeftInverse.injective (firstCoordsProj_rankLiftVec hr ε)

private lemma rankLiftVec_tail_apply {n d r : ℕ} (hr : d ≤ r) (ε : Fin (r - d) → Bool)
    (x : Fin d → ZMod n) (j : Fin (r - d)) :
    rankLiftVec hr ε x ⟨d + j.1, by omega⟩ = if ε j then 1 else 0 := by
  have hnotlt : ¬ (d + j.1 < d) := by omega
  simp [rankLiftVec, hnotlt]

private lemma rankLiftVec_ne_of_ne {n d r : ℕ} (hn : 2 ≤ n) (hr : d ≤ r)
    {ε₁ ε₂ : Fin (r - d) → Bool} (hne : ε₁ ≠ ε₂) (x₁ x₂ : Fin d → ZMod n) :
    rankLiftVec hr ε₁ x₁ ≠ rankLiftVec hr ε₂ x₂ := by
  have : Fact (1 < n) := ⟨hn⟩
  intro heq
  apply hne
  ext j
  have hj := congr_fun heq ⟨d + j.1, by omega⟩
  rw [rankLiftVec_tail_apply, rankLiftVec_tail_apply] at hj
  cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> simp [h1, h2] at hj ⊢

private lemma seqMult_rankLiftVec_rankLiftSeq {n d r : ℕ} (hn : 2 ≤ n) (hr : d ≤ r)
    (S : Multiset (Fin d → ZMod n)) (ε : Fin (r - d) → Bool) (x : Fin d → ZMod n) :
    seqMult (rankLiftVec hr ε x) (rankLiftSeq hr S) = seqMult x S := by
  rw [rankLiftSeq_eq_sum_rankLiftVec, seqMult_finset_sum, Finset.sum_eq_single ε]
  · exact seqMult_map_injective (rankLiftVec_injective hr ε) x S
  · intro ε' _ hne
    exact seqMult_map_eq_zero_of_forall_ne (rankLiftVec hr ε') fun x' _ ↦
      rankLiftVec_ne_of_ne hn hr hne x' x
  · intro habs
    exact False.elim (habs (Finset.mem_univ ε))

private lemma eq_zero_of_not_hasZeroSumSubseq_one {G : Type*} [AddCommMonoid G] [Subsingleton G]
    {S : Multiset G} (hS : ¬ HasZeroSumSubseq 1 S) : S = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  exact hS (hasZeroSumSubseq_iff.mpr
    ⟨{x}, Multiset.singleton_le.mpr hx, Multiset.card_singleton x, Subsingleton.elim _ _⟩)

/-- If `S` has no $n$-term zero-sum subsequence over `Fin d → ZMod n`, then `rankLiftSeq hr S` has
no $n$-term zero-sum subsequence over `Fin r → ZMod n`. -/
theorem not_hasZeroSumSubseq_rankLiftSeq {n d r : ℕ} (hr : d ≤ r)
    {S : Multiset (Fin d → ZMod n)} (hS : ¬ HasZeroSumSubseq n S) :
    ¬ HasZeroSumSubseq n (rankLiftSeq hr S) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact False.elim (hS (hasZeroSumSubseq_zero_left S))
  rcases eq_or_ne n 1 with rfl | hn1
  · have h0 : S = 0 := eq_zero_of_not_hasZeroSumSubseq_one hS
    subst h0
    simp
  have hn : 2 ≤ n := by omega
  rw [hasZeroSumSubseq_iff]
  rintro ⟨W, hWle, hWcard, hWsum⟩
  have hWne : W ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hWcard
    omega
  obtain ⟨y₀, hy₀W⟩ := Multiset.exists_mem_of_ne_zero hWne
  have hy₀_mem : y₀ ∈ rankLiftSeq hr S := Multiset.mem_of_le hWle hy₀W
  rw [rankLiftSeq_eq_sum_rankLiftVec, mem_finset_sum_multiset] at hy₀_mem
  rcases hy₀_mem with ⟨ε₀, -, hy₀_map⟩
  rcases Multiset.mem_map.mp hy₀_map with ⟨x₀, -, rfl⟩
  have htail_const : ∀ y ∈ W, ∀ j : Fin (r - d),
      y ⟨d + j.1, by omega⟩ = rankLiftVec hr ε₀ x₀ ⟨d + j.1, by omega⟩ := by
    intro y hyW j
    let idx : Fin r := ⟨d + j.1, by omega⟩
    let πj : (Fin r → ZMod n) →+ ZMod n := Pi.evalAddMonoidHom (fun _ ↦ ZMod n) idx
    have hcard_j : (W.map πj).card = n := by simp [hWcard]
    have hsum_j : (W.map πj).sum = 0 := by rw [← map_multiset_sum πj, hWsum, map_zero]
    have hbin_j : ∀ z ∈ W.map πj, z = 0 ∨ z = 1 := by
      intro z hz
      rcases Multiset.mem_map.mp hz with ⟨u, huW, rfl⟩
      have hu_mem : u ∈ rankLiftSeq hr S := Multiset.mem_of_le hWle huW
      rw [rankLiftSeq_eq_sum_rankLiftVec, mem_finset_sum_multiset] at hu_mem
      rcases hu_mem with ⟨ε, -, hu_map⟩
      rcases Multiset.mem_map.mp hu_map with ⟨x, -, rfl⟩
      change rankLiftVec hr ε x idx = 0 ∨ rankLiftVec hr ε x idx = 1
      rw [rankLiftVec_tail_apply]
      cases ε j <;> simp
    exact eq_of_mem_of_binary_zero_sum hn hcard_j hsum_j hbin_j
      (Multiset.mem_map_of_mem πj hyW) (Multiset.mem_map_of_mem πj hy₀W)
  have hW_single : W ≤ S.map (rankLiftVec hr ε₀) := by
    rw [le_iff_forall_seqMult_le]
    intro y
    by_cases hyW : y ∈ W
    · have hy_mem : y ∈ rankLiftSeq hr S := Multiset.mem_of_le hWle hyW
      rw [rankLiftSeq_eq_sum_rankLiftVec, mem_finset_sum_multiset] at hy_mem
      rcases hy_mem with ⟨ε, -, hy_map⟩
      rcases Multiset.mem_map.mp hy_map with ⟨x, -, rfl⟩
      have hε : ε = ε₀ := by
        by_contra hne
        have : Fact (1 < n) := ⟨hn⟩
        have hdiff : ∃ j, ε j ≠ ε₀ j := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        rcases hdiff with ⟨j, hjne⟩
        have hconst := htail_const (rankLiftVec hr ε x) hyW j
        rw [rankLiftVec_tail_apply, rankLiftVec_tail_apply] at hconst
        cases h1 : ε j <;> cases h2 : ε₀ j <;> simp [h1, h2] at hjne hconst
      rw [hε]
      calc
        seqMult (rankLiftVec hr ε₀ x) W ≤
            seqMult (rankLiftVec hr ε₀ x) (rankLiftSeq hr S) := seqMult_le_of_le _ hWle
        _ = seqMult x S := seqMult_rankLiftVec_rankLiftSeq hn hr S ε₀ x
        _ = seqMult (rankLiftVec hr ε₀ x) (S.map (rankLiftVec hr ε₀)) :=
          (seqMult_map_injective (rankLiftVec_injective hr ε₀) x S).symm
    · rw [seqMult_eq_zero_iff.mpr hyW]
      exact Nat.zero_le _
  have hsub_map : HasZeroSumSubseq n (S.map (rankLiftVec hr ε₀)) :=
    hasZeroSumSubseq_iff.mpr ⟨W, hW_single, hWcard, hWsum⟩
  have hsub_proj := hsub_map.map (firstCoordsProj hr)
  have hmap_eq : (S.map (rankLiftVec hr ε₀)).map (firstCoordsProj hr) = S := by
    rw [Multiset.map_map]
    simp [firstCoordsProj_rankLiftVec]
  rw [hmap_eq] at hsub_proj
  exact hS hsub_proj

/-- For `n ≥ 2` and `d ≤ r`, every multiplicity occurring in `S` also occurs among the elements of
`rankLiftSeq hr S`. -/
theorem exists_mem_seqMult_rankLiftSeq {n d r : ℕ} (hn : 2 ≤ n) (hr : d ≤ r)
    (S : Multiset (Fin d → ZMod n)) :
    ∀ x ∈ S, ∃ y ∈ rankLiftSeq hr S, seqMult y (rankLiftSeq hr S) = seqMult x S := by
  intro x hx
  let ε₀ : Fin (r - d) → Bool := fun _ ↦ false
  refine ⟨rankLiftVec hr ε₀ x, ?_, seqMult_rankLiftVec_rankLiftSeq hn hr S ε₀ x⟩
  rw [rankLiftSeq_eq_sum_rankLiftVec, mem_finset_sum_multiset]
  exact ⟨ε₀, Finset.mem_univ ε₀, Multiset.mem_map_of_mem (rankLiftVec hr ε₀) hx⟩

/-- For `n ≥ 2` and `d ≤ r`, every element `x : Fin d → ZMod n` has a lift in `Fin r → ZMod n`
whose multiplicity in `rankLiftSeq hr S` equals `seqMult x S`. -/
theorem exists_seqMult_rankLiftSeq {n d r : ℕ} (hn : 2 ≤ n) (hr : d ≤ r)
    (S : Multiset (Fin d → ZMod n)) (x : Fin d → ZMod n) :
    ∃ y : Fin r → ZMod n, seqMult y (rankLiftSeq hr S) = seqMult x S :=
  ⟨rankLiftVec hr (fun _ ↦ false) x,
    seqMult_rankLiftVec_rankLiftSeq hn hr S (fun _ ↦ false) x⟩

/-- Rank-lifting lemma: if `S` is a sequence over `Fin d → ZMod n` with no $n$-term zero-sum
subsequence and `d ≤ r`, then there exists a sequence `S'` over `Fin r → ZMod n` of length
`2 ^ (r - d) * S.card` with no $n$-term zero-sum subsequence such that every multiplicity occurring
in `S` also occurs in `S'`. -/
theorem exists_seq_card_two_pow_mul_of_not_hasZeroSumSubseq {n d r : ℕ}
    {S : Multiset (Fin d → ZMod n)} (hS : ¬ HasZeroSumSubseq n S) (hr : d ≤ r) :
    ∃ S' : Multiset (Fin r → ZMod n),
      S'.card = 2 ^ (r - d) * S.card ∧
      ¬ HasZeroSumSubseq n S' ∧
      (∀ x ∈ S, ∃ y ∈ S', seqMult y S' = seqMult x S) ∧
      (∀ x : Fin d → ZMod n, ∃ y : Fin r → ZMod n, seqMult y S' = seqMult x S) := by
  refine ⟨rankLiftSeq hr S, card_rankLiftSeq hr S, not_hasZeroSumSubseq_rankLiftSeq hr hS, ?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact False.elim (hS (hasZeroSumSubseq_zero_left S))
    rcases eq_or_ne n 1 with rfl | hn1
    · have h0 : S = 0 := eq_zero_of_not_hasZeroSumSubseq_one hS
      subst h0
      simp
    exact exists_mem_seqMult_rankLiftSeq (by omega) hr S
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact False.elim (hS (hasZeroSumSubseq_zero_left S))
    rcases eq_or_ne n 1 with rfl | hn1
    · have h0 : S = 0 := eq_zero_of_not_hasZeroSumSubseq_one hS
      subst h0
      exact fun _ ↦ ⟨0, by simp⟩
    exact exists_seqMult_rankLiftSeq (by omega) hr S

/-! ### Power-of-two evaluation and Property D / Property C -/

private def doubleZModHom (k : ℕ) [NeZero k] : ZMod k →+ ZMod (2 * k) where
  toFun u := ((2 * u.val : ℕ) : ZMod (2 * k))
  map_zero' := by simp
  map_add' u v := by
    rw [ZMod.val_add]
    have hmul : 2 * u.val + 2 * v.val =
        (2 * k) * ((u.val + v.val) / k) + 2 * ((u.val + v.val) % k) := by
      calc
        2 * u.val + 2 * v.val = 2 * (u.val + v.val) := (Nat.mul_add 2 u.val v.val).symm
        _ = 2 * (k * ((u.val + v.val) / k) + (u.val + v.val) % k) := by rw [Nat.div_add_mod]
        _ = (2 * k) * ((u.val + v.val) / k) + 2 * ((u.val + v.val) % k) := by
          rw [Nat.mul_add, Nat.mul_assoc]
    have hcast : ((2 * u.val + 2 * v.val : ℕ) : ZMod (2 * k)) =
        ((2 * ((u.val + v.val) % k) : ℕ) : ZMod (2 * k)) := by
      rw [hmul, Nat.cast_add, Nat.cast_mul (2 * k), ZMod.natCast_self, zero_mul, zero_add]
    rw [← Nat.cast_add, hcast]

private def doublePiHom (k r : ℕ) [NeZero k] :
    (Fin r → ZMod k) →+ (Fin r → ZMod (2 * k)) where
  toFun u i := doubleZModHom k (u i)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

private def halfSumVec (k r : ℕ) (x y : Fin r → ZMod (2 * k)) : Fin r → ZMod k :=
  fun i ↦ ((((x i).val + (y i).val) / 2 : ℕ) : ZMod k)

private lemma doublePiHom_halfSumVec {k r : ℕ} (hk : 2 ≤ k)
    {x y : Fin r → ZMod (2 * k)}
    (hπ : evenModTwoHom r (dvd_mul_right 2 k) x = evenModTwoHom r (dvd_mul_right 2 k) y) :
    let _ : NeZero k := ⟨by omega⟩
    doublePiHom k r (halfSumVec k r x y) = x + y := by
  let _ : NeZero k := ⟨by omega⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  ext i
  have hi : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) (x i) =
      ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) (y i) := congr_fun hπ i
  have hxcast : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) (x i) = ((x i).val : ZMod 2) := by
    have h1 := map_natCast (ZMod.castHom (dvd_mul_right 2 k) (ZMod 2)) (x i).val
    rwa [ZMod.natCast_zmod_val (x i)] at h1
  have hycast : ZMod.castHom (dvd_mul_right 2 k) (ZMod 2) (y i) = ((y i).val : ZMod 2) := by
    have h1 := map_natCast (ZMod.castHom (dvd_mul_right 2 k) (ZMod 2)) (y i).val
    rwa [ZMod.natCast_zmod_val (y i)] at h1
  rw [hxcast, hycast] at hi
  have hsum2 : (((x i).val + (y i).val : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_add, hi]
    exact zmod_two_add_self _
  have hdvd : 2 ∣ (x i).val + (y i).val :=
    (ZMod.natCast_eq_zero_iff ((x i).val + (y i).val) 2).mp hsum2
  let m : ℕ := ((x i).val + (y i).val) / 2
  have hm2 : 2 * m = (x i).val + (y i).val := Nat.mul_div_cancel' hdvd
  change ((2 * (m : ZMod k).val : ℕ) : ZMod (2 * k)) = x i + y i
  rw [ZMod.val_natCast]
  have hmul : 2 * m = (2 * k) * (m / k) + 2 * (m % k) := by
    calc
      2 * m = 2 * (k * (m / k) + m % k) := by rw [Nat.div_add_mod]
      _ = (2 * k) * (m / k) + 2 * (m % k) := by rw [Nat.mul_add, Nat.mul_assoc]
  have hcast : ((2 * m : ℕ) : ZMod (2 * k)) = ((2 * (m % k) : ℕ) : ZMod (2 * k)) := by
    rw [hmul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [← hcast, hm2, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private lemma sum_map_fst_add_sum_map_snd {G : Type*} [AddCommMonoid G] (Q : Multiset (G × G)) :
    (Q.map Prod.fst + Q.map Prod.snd).sum = (Q.map fun p ↦ p.1 + p.2).sum := by
  induction Q using Multiset.induction_on with
  | empty => simp
  | cons p Q ih =>
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, Multiset.sum_cons] at ih ⊢
    rw [← ih]
    ac_rfl

private lemma exists_pairing_card_div_two {α : Type*} (M : Multiset α) :
    ∃ Q : Multiset (α × α),
      Q.map Prod.fst + Q.map Prod.snd ≤ M ∧ Q.card = M.card / 2 := by
  suffices ∀ m : ℕ, ∀ M : Multiset α, M.card = m →
      ∃ Q : Multiset (α × α), Q.map Prod.fst + Q.map Prod.snd ≤ M ∧ Q.card = m / 2 from
    this M.card M rfl
  intro m
  refine Nat.strongRecOn m fun m ih M hcard ↦ ?_
  by_cases hm : m < 2
  · exact ⟨0, by simp, by simp [Nat.div_eq_of_lt hm]⟩
  · have hne₀ : M ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard
      omega
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne₀
    rcases Multiset.exists_cons_of_mem hx with ⟨M₁, rfl⟩
    have hcard₁ : M₁.card = m - 1 := by simp at hcard; omega
    have hne₁ : M₁ ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard₁
      omega
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne₁
    rcases Multiset.exists_cons_of_mem hy with ⟨M₂, rfl⟩
    have hcard₂ : M₂.card = m - 2 := by simp at hcard₁; omega
    rcases ih (m - 2) (by omega) M₂ hcard₂ with ⟨Q₂, hQ₂le, hQ₂card⟩
    refine ⟨(x, y) ::ₘ Q₂, ?_, by simp [hQ₂card]; omega⟩
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.cons_add, Multiset.add_cons]
    exact Multiset.cons_le_cons x (Multiset.cons_le_cons y hQ₂le)

private lemma sum_filter_eq_self {α β : Type*} [Fintype β] [DecidableEq β] (f : α → β)
    (S : Multiset α) :
    (∑ b : β, S.filter fun a ↦ f a = b) = S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    have hstep : ∀ b : β,
        Multiset.filter (fun x ↦ f x = b) (a ::ₘ S) =
          (if f a = b then {a} else 0) + Multiset.filter (fun x ↦ f x = b) S := by
      intro b
      by_cases h : f a = b <;> simp [h]
    simp_rw [hstep, Finset.sum_add_distrib, ih]
    simp

private lemma map_fst_add_map_snd_finset_sum {ι α : Type*} (s : Finset ι)
    (Q : ι → Multiset (α × α)) :
    (∑ i ∈ s, Q i).map Prod.fst + (∑ i ∈ s, Q i).map Prod.snd =
      ∑ i ∈ s, ((Q i).map Prod.fst + (Q i).map Prod.snd) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Multiset.map_add, ← ih]
    ac_rfl

private lemma nsmul_finset_sum_multiset {ι α : Type*} (m : ℕ) (s : Finset ι)
    (f : ι → Multiset α) :
    m • ∑ i ∈ s, f i = ∑ i ∈ s, m • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, smul_add, ih]

private lemma hasZeroSumSubseq_of_halfSum_pairing {k r : ℕ} (hk : 2 ≤ k)
    {S : Multiset (Fin r → ZMod (2 * k))}
    {Q : Multiset ((Fin r → ZMod (2 * k)) × (Fin r → ZMod (2 * k)))}
    (hQle : Q.map Prod.fst + Q.map Prod.snd ≤ S)
    (hQmod : ∀ p ∈ Q,
      evenModTwoHom r (dvd_mul_right 2 k) p.1 = evenModTwoHom r (dvd_mul_right 2 k) p.2)
    (hP : HasZeroSumSubseq k (Q.map fun p ↦ halfSumVec k r p.1 p.2)) :
    HasZeroSumSubseq (2 * k) S := by
  let _ : NeZero k := ⟨by omega⟩
  rcases hasZeroSumSubseq_iff.mp hP with ⟨T, hTP, hTcard, hTsum⟩
  rcases exists_le_of_le_map
    (fun p : (Fin r → ZMod (2 * k)) × (Fin r → ZMod (2 * k)) ↦ halfSumVec k r p.1 p.2) hTP with
    ⟨Q', hQ'Q, rfl⟩
  rw [Multiset.card_map] at hTcard
  let W := Q'.map Prod.fst + Q'.map Prod.snd
  have hWle : W ≤ S :=
    (add_le_add (Multiset.map_le_map hQ'Q) (Multiset.map_le_map hQ'Q)).trans hQle
  have hWcard : W.card = 2 * k := by simp [W, hTcard, two_mul]
  have hWsum : W.sum = 0 := by
    rw [sum_map_fst_add_sum_map_snd]
    have hmap_eq : (Q'.map fun p ↦ p.1 + p.2) =
        (Q'.map fun p ↦ doublePiHom k r (halfSumVec k r p.1 p.2)) :=
      Multiset.map_congr rfl fun p hp ↦
        (doublePiHom_halfSumVec hk (hQmod p (Multiset.mem_of_le hQ'Q hp))).symm
    have hcomp :
        (Q'.map fun p ↦ doublePiHom k r (halfSumVec k r p.1 p.2)) =
          (Q'.map fun p ↦ halfSumVec k r p.1 p.2).map (doublePiHom k r) := by
      rw [Multiset.map_map]
      rfl
    rw [hmap_eq, hcomp, ← map_multiset_sum (doublePiHom k r), hTsum, map_zero]
  exact hasZeroSumSubseq_iff.mpr ⟨W, hWle, hWcard, hWsum⟩

private lemma two_pow_base_step (r : ℕ) :
    (∀ S : Multiset (Fin r → ZMod 2), 2 ^ r * (2 - 1) + 1 ≤ S.card → HasZeroSumSubseq 2 S) ∧
    (∀ S : Multiset (Fin r → ZMod 2), S.card = 2 ^ r * (2 - 1) → ¬ HasZeroSumSubseq 2 S →
      ∃ T : Multiset (Fin r → ZMod 2), T.Nodup ∧ S = (2 - 1) • T) := by
  have hadd_self : ∀ g : Fin r → ZMod 2, g + g = 0 := fun g ↦ by
    ext i
    exact zmod_two_add_self (g i)
  refine ⟨?_, ?_⟩
  · intro S hScard
    have hnotnd : ¬ S.Nodup := by
      intro hnd
      let s : Finset (Fin r → ZMod 2) := ⟨S, hnd⟩
      have hs : S.card ≤ 2 ^ r := by
        calc
          S.card = s.card := rfl
          _ ≤ (Finset.univ : Finset (Fin r → ZMod 2)).card := Finset.card_le_univ s
          _ = 2 ^ r := by simp
      omega
    rw [nodup_iff_seqMult_le_one] at hnotnd
    push Not at hnotnd
    rcases hnotnd with ⟨x, hx⟩
    exact hasZeroSumSubseq_iff.mpr ⟨Multiset.replicate 2 x,
      replicate_le_iff_le_seqMult.mpr hx, Multiset.card_replicate 2 x, by simp [hadd_self x]⟩
  · intro S _ hSnot
    have hSnot' : ¬ HasZeroSumSubseq 2 ((2 - 1) • S) := by simpa using hSnot
    exact ⟨S, nodup_of_not_hasZeroSumSubseq_nsmul (k := 2) (by decide)
      (fun g _ ↦ by rw [two_nsmul]; exact hadd_self g) hSnot', (one_nsmul S).symm⟩

private def modTwoFiber (k r : ℕ) (S : Multiset (Fin r → ZMod (2 * k)))
    (c : Fin r → ZMod 2) : Multiset (Fin r → ZMod (2 * k)) :=
  S.filter fun x ↦ evenModTwoHom r (dvd_mul_right 2 k) x = c

private noncomputable def fiberPairing (k r : ℕ) (S : Multiset (Fin r → ZMod (2 * k)))
    (c : Fin r → ZMod 2) : Multiset ((Fin r → ZMod (2 * k)) × (Fin r → ZMod (2 * k))) :=
  (exists_pairing_card_div_two (modTwoFiber k r S c)).choose

private lemma fiberPairing_le (k r : ℕ) (S : Multiset (Fin r → ZMod (2 * k)))
    (c : Fin r → ZMod 2) :
    (fiberPairing k r S c).map Prod.fst + (fiberPairing k r S c).map Prod.snd ≤
      modTwoFiber k r S c :=
  (exists_pairing_card_div_two (modTwoFiber k r S c)).choose_spec.1

private lemma card_fiberPairing (k r : ℕ) (S : Multiset (Fin r → ZMod (2 * k)))
    (c : Fin r → ZMod 2) :
    (fiberPairing k r S c).card = (modTwoFiber k r S c).card / 2 :=
  (exists_pairing_card_div_two (modTwoFiber k r S c)).choose_spec.2

private lemma mod_eq_of_le_modTwoFiber {k r : ℕ} {c : Fin r → ZMod 2}
    {Q : Multiset ((Fin r → ZMod (2 * k)) × (Fin r → ZMod (2 * k)))}
    {S : Multiset (Fin r → ZMod (2 * k))}
    (hle : Q.map Prod.fst + Q.map Prod.snd ≤ modTwoFiber k r S c) :
    ∀ p ∈ Q,
      evenModTwoHom r (dvd_mul_right 2 k) p.1 = evenModTwoHom r (dvd_mul_right 2 k) p.2 := by
  intro p hp
  have hp1 : p.1 ∈ modTwoFiber k r S c :=
    Multiset.mem_of_le hle (Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem Prod.fst hp)))
  have hp2 : p.2 ∈ modTwoFiber k r S c :=
    Multiset.mem_of_le hle (Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem Prod.snd hp)))
  rw [(Multiset.mem_filter.mp hp1).2, (Multiset.mem_filter.mp hp2).2]

private lemma sum_modTwoFiber (k r : ℕ) (S : Multiset (Fin r → ZMod (2 * k))) :
    (∑ c : Fin r → ZMod 2, modTwoFiber k r S c) = S :=
  sum_filter_eq_self (evenModTwoHom r (dvd_mul_right 2 k)) S

private lemma card_decomp_modTwoFiber (k r : ℕ) (S : Multiset (Fin r → ZMod (2 * k))) :
    S.card =
      2 * (∑ c : Fin r → ZMod 2, ((modTwoFiber k r S c).card / 2)) +
        ∑ c : Fin r → ZMod 2, ((modTwoFiber k r S c).card % 2) := by
  have hsum : ∑ c : Fin r → ZMod 2, (modTwoFiber k r S c).card = S.card := by
    rw [← card_finset_sum_multiset, sum_modTwoFiber]
  rw [← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ (Nat.div_add_mod (modTwoFiber k r S c).card 2).symm

private noncomputable def fullFiberPairing (k r : ℕ) (S : Multiset (Fin r → ZMod (2 * k))) :
    Multiset ((Fin r → ZMod (2 * k)) × (Fin r → ZMod (2 * k))) :=
  ∑ c : Fin r → ZMod 2, fiberPairing k r S c

private lemma fullFiberPairing_le (k r : ℕ) (S : Multiset (Fin r → ZMod (2 * k))) :
    (fullFiberPairing k r S).map Prod.fst + (fullFiberPairing k r S).map Prod.snd ≤ S := by
  rw [fullFiberPairing, map_fst_add_map_snd_finset_sum]
  exact (Finset.sum_le_sum fun c _ ↦ fiberPairing_le k r S c).trans (sum_modTwoFiber k r S).le

private lemma fullFiberPairing_mod (k r : ℕ) (S : Multiset (Fin r → ZMod (2 * k))) :
    ∀ p ∈ fullFiberPairing k r S,
      evenModTwoHom r (dvd_mul_right 2 k) p.1 = evenModTwoHom r (dvd_mul_right 2 k) p.2 := by
  intro p hp
  rcases mem_finset_sum_multiset.mp hp with ⟨c, -, hpc⟩
  exact mod_eq_of_le_modTwoFiber (fiberPairing_le k r S c) p hpc

private lemma card_fullFiberPairing (k r : ℕ) (S : Multiset (Fin r → ZMod (2 * k))) :
    (fullFiberPairing k r S).card = ∑ c : Fin r → ZMod 2, ((modTwoFiber k r S c).card / 2) := by
  rw [fullFiberPairing, card_finset_sum_multiset]
  exact Finset.sum_congr rfl fun c _ ↦ card_fiberPairing k r S c

private lemma sum_mod_two_modTwoFiber_le (k r : ℕ) (S : Multiset (Fin r → ZMod (2 * k))) :
    ∑ c : Fin r → ZMod 2, ((modTwoFiber k r S c).card % 2) ≤ 2 ^ r := by
  calc
    ∑ c : Fin r → ZMod 2, ((modTwoFiber k r S c).card % 2) ≤ ∑ _ : Fin r → ZMod 2, 1 :=
      Finset.sum_le_sum fun c _ ↦ by omega
    _ = 2 ^ r := by simp

private lemma two_pow_inductive_step {k r : ℕ} (hk : 2 ≤ k)
    (ihI : ∀ P : Multiset (Fin r → ZMod k), 2 ^ r * (k - 1) + 1 ≤ P.card → HasZeroSumSubseq k P)
    (ihII : ∀ P : Multiset (Fin r → ZMod k), P.card = 2 ^ r * (k - 1) → ¬ HasZeroSumSubseq k P →
      ∃ U : Multiset (Fin r → ZMod k), U.Nodup ∧ P = (k - 1) • U) :
    (∀ S : Multiset (Fin r → ZMod (2 * k)),
      2 ^ r * (2 * k - 1) + 1 ≤ S.card → HasZeroSumSubseq (2 * k) S) ∧
    (∀ S : Multiset (Fin r → ZMod (2 * k)),
      S.card = 2 ^ r * (2 * k - 1) → ¬ HasZeroSumSubseq (2 * k) S →
      ∃ T : Multiset (Fin r → ZMod (2 * k)), T.Nodup ∧ S = (2 * k - 1) • T) := by
  let _ : NeZero k := ⟨by omega⟩
  let f := evenModTwoHom r (dvd_mul_right 2 k)
  have harith : 2 ^ r * (2 * k - 1) = 2 * (2 ^ r * (k - 1)) + 2 ^ r := by
    have hk2 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [hk2, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]
  refine ⟨?_, ?_⟩
  · intro S hScard
    have hdecomp := card_decomp_modTwoFiber k r S
    have hmod_le := sum_mod_two_modTwoFiber_le k r S
    have hQcard : 2 ^ r * (k - 1) + 1 ≤ (fullFiberPairing k r S).card := by
      have hQc_sum := card_fullFiberPairing k r S
      omega
    exact hasZeroSumSubseq_of_halfSum_pairing hk (fullFiberPairing_le k r S)
      (fullFiberPairing_mod k r S) (ihI _ (by simpa using hQcard))
  · intro S hScard hSnot
    have hQcard_le : ∑ c : Fin r → ZMod 2, ((modTwoFiber k r S c).card / 2) ≤ 2 ^ r * (k - 1) := by
      by_contra hlt
      have hge : 2 ^ r * (k - 1) + 1 ≤
          ((fullFiberPairing k r S).map fun p ↦ halfSumVec k r p.1 p.2).card := by
        rw [Multiset.card_map, card_fullFiberPairing]
        omega
      exact hSnot (hasZeroSumSubseq_of_halfSum_pairing hk (fullFiberPairing_le k r S)
        (fullFiberPairing_mod k r S) (ihI _ hge))
    have hdecomp := card_decomp_modTwoFiber k r S
    have hmod_le_each :
        ∀ c ∈ (Finset.univ : Finset (Fin r → ZMod 2)), (modTwoFiber k r S c).card % 2 ≤ 1 :=
      fun c _ ↦ by omega
    have hmod_sum_le := sum_mod_two_modTwoFiber_le k r S
    have hdiv_sum : ∑ c : Fin r → ZMod 2, ((modTwoFiber k r S c).card / 2) = 2 ^ r * (k - 1) := by
      omega
    have hmod_sum :
        ∑ c : Fin r → ZMod 2, ((modTwoFiber k r S c).card % 2) = ∑ _ : Fin r → ZMod 2, 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, smul_eq_mul, mul_one]
      omega
    have hmod_one : ∀ c : Fin r → ZMod 2, (modTwoFiber k r S c).card % 2 = 1 := fun c ↦
      (Finset.sum_eq_sum_iff_of_le hmod_le_each).mp hmod_sum c (Finset.mem_univ c)
    have hfiber_const :
        ∀ c : Fin r → ZMod 2, ∀ x ∈ modTwoFiber k r S c, ∀ y ∈ modTwoFiber k r S c, x = y := by
      intro c₀ x hx y hy
      by_contra hne
      rcases Multiset.exists_cons_of_mem hx with ⟨M₁, hM₁⟩
      have hyM₁ : y ∈ M₁ := (Multiset.mem_cons.mp (hM₁ ▸ hy)).resolve_left (Ne.symm hne)
      rcases Multiset.exists_cons_of_mem hyM₁ with ⟨M₂, rfl⟩
      have hM₂ne : M₂ ≠ 0 := fun h0 ↦ by have hc₀ := hmod_one c₀; simp [hM₁, h0] at hc₀
      obtain ⟨z, hzM₂⟩ := Multiset.exists_mem_of_ne_zero hM₂ne
      rcases Multiset.exists_cons_of_mem hzM₂ with ⟨R₀, rfl⟩
      rcases exists_pairing_card_div_two R₀ with ⟨Qrem, hQrem_le, hQrem_card⟩
      let Qrest := Qrem + ∑ c ∈ Finset.univ.erase c₀, fiberPairing k r S c
      let Prest := Qrest.map fun p ↦ halfSumVec k r p.1 p.2
      have hreplace_not : ∀ {a b : Fin r → ZMod (2 * k)},
          modTwoFiber k r S c₀ = a ::ₘ b ::ₘ z ::ₘ R₀ →
          f a = f z ∧ ¬ HasZeroSumSubseq k (halfSumVec k r a z ::ₘ Prest) := by
        intro a b hSc₀_eq
        let Qa := (a, z) ::ₘ Qrest
        have hQa_c₀ : ((a, z) ::ₘ Qrem).map Prod.fst + ((a, z) ::ₘ Qrem).map Prod.snd ≤
            modTwoFiber k r S c₀ := by
          rw [hSc₀_eq, Multiset.map_cons, Multiset.map_cons, Multiset.cons_add, Multiset.add_cons]
          exact Multiset.cons_le_cons a
            ((Multiset.cons_le_cons z hQrem_le).trans (Multiset.le_cons_self _ b))
        have hQa_le : Qa.map Prod.fst + Qa.map Prod.snd ≤ S := by
          have hsplit : Qa = ((a, z) ::ₘ Qrem) + ∑ c ∈ Finset.univ.erase c₀, fiberPairing k r S c :=
            (Multiset.cons_add (a, z) Qrem _).symm
          rw [hsplit, Multiset.map_add, Multiset.map_add]
          have hrearr :
              (((a, z) ::ₘ Qrem).map Prod.fst +
                  (∑ c ∈ Finset.univ.erase c₀, fiberPairing k r S c).map Prod.fst) +
                (((a, z) ::ₘ Qrem).map Prod.snd +
                  (∑ c ∈ Finset.univ.erase c₀, fiberPairing k r S c).map Prod.snd) =
              (((a, z) ::ₘ Qrem).map Prod.fst + ((a, z) ::ₘ Qrem).map Prod.snd) +
                ((∑ c ∈ Finset.univ.erase c₀, fiberPairing k r S c).map Prod.fst +
                  (∑ c ∈ Finset.univ.erase c₀, fiberPairing k r S c).map Prod.snd) := by ac_rfl
          rw [hrearr, map_fst_add_map_snd_finset_sum]
          calc
            _ ≤ modTwoFiber k r S c₀ + ∑ c ∈ Finset.univ.erase c₀, modTwoFiber k r S c :=
              add_le_add hQa_c₀ (Finset.sum_le_sum fun c _ ↦ fiberPairing_le k r S c)
            _ = ∑ c : Fin r → ZMod 2, modTwoFiber k r S c :=
              Finset.add_sum_erase Finset.univ (modTwoFiber k r S) (Finset.mem_univ c₀)
            _ = S := sum_modTwoFiber k r S
        have hQa_mod : ∀ p ∈ Qa, f p.1 = f p.2 := by
          intro p hp
          change p ∈ (a, z) ::ₘ (Qrem + ∑ c ∈ Finset.univ.erase c₀, fiberPairing k r S c) at hp
          rw [← Multiset.cons_add, Multiset.mem_add] at hp
          rcases hp with hpc₀ | hprest
          · exact mod_eq_of_le_modTwoFiber hQa_c₀ p hpc₀
          · rcases mem_finset_sum_multiset.mp hprest with ⟨c, -, hpc⟩
            exact mod_eq_of_le_modTwoFiber (fiberPairing_le k r S c) p hpc
        exact ⟨hQa_mod (a, z) (Multiset.mem_cons_self _ _), fun h ↦
          hSnot (hasZeroSumSubseq_of_halfSum_pairing hk hQa_le hQa_mod
            (by simpa [Qa, Prest] using h))⟩
      rcases hreplace_not hM₁ with ⟨hfxz, hP₁_not⟩
      rcases hreplace_not (hM₁.trans (Multiset.cons_swap x y (z ::ₘ R₀))) with ⟨hfyz, hP₂_not⟩
      have hSc₀_div : (modTwoFiber k r S c₀).card / 2 = Qrem.card + 1 := by
        have hc₀_card : (modTwoFiber k r S c₀).card = R₀.card + 3 := by simp [hM₁]
        have hc₀_odd := hmod_one c₀
        omega
      have hQrest_card : Qrest.card + 1 = 2 ^ r * (k - 1) := by
        have herase := Finset.add_sum_erase Finset.univ (fun c ↦ (modTwoFiber k r S c).card / 2)
          (Finset.mem_univ c₀)
        rw [hdiv_sum] at herase
        have hsum_Qc : (∑ c ∈ Finset.univ.erase c₀, fiberPairing k r S c).card =
            ∑ c ∈ Finset.univ.erase c₀, ((modTwoFiber k r S c).card / 2) := by
          rw [card_finset_sum_multiset]
          exact Finset.sum_congr rfl fun c _ ↦ card_fiberPairing k r S c
        simp only [Qrest, Multiset.card_add, hsum_Qc]
        omega
      let u₁ := halfSumVec k r x z
      let u₂ := halfSumVec k r y z
      have hu_ne : u₁ ≠ u₂ := fun hu_eq ↦ hne <| add_right_cancel <|
        (doublePiHom_halfSumVec hk hfxz).symm.trans
          ((congrArg (doublePiHom k r) hu_eq).trans (doublePiHom_halfSumVec hk hfyz))
      have hP₁_card : (u₁ ::ₘ Prest).card = 2 ^ r * (k - 1) := by simp [Prest, hQrest_card]
      have hP₂_card : (u₂ ::ₘ Prest).card = 2 ^ r * (k - 1) := by simp [Prest, hQrest_card]
      rcases ihII (u₁ ::ₘ Prest) hP₁_card hP₁_not with ⟨U₁, hU₁nd, hP₁_eq⟩
      rcases ihII (u₂ ::ₘ Prest) hP₂_card hP₂_not with ⟨U₂, hU₂nd, hP₂_eq⟩
      have hmult_P₁ : seqMult u₁ (u₁ ::ₘ Prest) = k - 1 := by
        have hpos : 0 < seqMult u₁ (u₁ ::ₘ Prest) := by simp
        have hle1 : seqMult u₁ U₁ ≤ 1 := nodup_iff_seqMult_le_one.mp hU₁nd u₁
        have hm := congrArg (seqMult u₁) hP₁_eq
        rw [seqMult_nsmul] at hm
        by_cases h0 : seqMult u₁ U₁ = 0
        · rw [h0, mul_zero] at hm; omega
        · have h1 : seqMult u₁ U₁ = 1 := by omega
          rw [h1, mul_one] at hm; exact hm
      have hmult_Prest : seqMult u₁ Prest = k - 2 := by
        rw [seqMult_cons_self] at hmult_P₁; omega
      have hk_eq_two : k = 2 := by
        have hm2 : seqMult u₁ (u₂ ::ₘ Prest) = k - 2 := by
          rw [seqMult_cons_of_ne hu_ne, hmult_Prest]
        have hle1 : seqMult u₁ U₂ ≤ 1 := nodup_iff_seqMult_le_one.mp hU₂nd u₁
        have hm := congrArg (seqMult u₁) hP₂_eq
        rw [seqMult_nsmul, hm2] at hm
        by_cases h0 : seqMult u₁ U₂ = 0
        · rw [h0, mul_zero] at hm; omega
        · have h1 : seqMult u₁ U₂ = 1 := by omega
          rw [h1, mul_one] at hm; omega
      subst hk_eq_two
      simp only [Nat.reduceSub, one_nsmul] at hP₁_eq hP₂_eq
      rw [← hP₁_eq] at hU₁nd
      rw [← hP₂_eq] at hU₂nd
      let s₁ : Finset (Fin r → ZMod 2) := ⟨u₁ ::ₘ Prest, hU₁nd⟩
      have hs₁_card : s₁.card = Fintype.card (Fin r → ZMod 2) := by
        change (u₁ ::ₘ Prest).card = Fintype.card (Fin r → ZMod 2)
        rw [hP₁_card]; simp
      have hs₁_univ : s₁ = Finset.univ := Finset.eq_univ_of_card s₁ hs₁_card
      have hu₂_mem : u₂ ∈ u₁ ::ₘ Prest := by
        change u₂ ∈ s₁; rw [hs₁_univ]; exact Finset.mem_univ u₂
      have hu₂_Prest : u₂ ∈ Prest := (Multiset.mem_cons.mp hu₂_mem).resolve_left (Ne.symm hu_ne)
      exact (Multiset.nodup_cons.mp hU₂nd).1 hu₂_Prest
    have hSc_ne : ∀ c : Fin r → ZMod 2, modTwoFiber k r S c ≠ 0 :=
      fun c h0 ↦ by have hc := hmod_one c; simp [h0] at hc
    let g : (Fin r → ZMod 2) → (Fin r → ZMod (2 * k)) :=
      fun c ↦ (Multiset.exists_mem_of_ne_zero (hSc_ne c)).choose
    have hg_mem : ∀ c, g c ∈ modTwoFiber k r S c :=
      fun c ↦ (Multiset.exists_mem_of_ne_zero (hSc_ne c)).choose_spec
    have hfg : ∀ c, f (g c) = c := fun c ↦ (Multiset.mem_filter.mp (hg_mem c)).2
    have hg_inj : Function.Injective g := Function.LeftInverse.injective hfg
    have hSc_rep : ∀ c, modTwoFiber k r S c = Multiset.replicate (modTwoFiber k r S c).card (g c) :=
      fun c ↦ Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦ hfiber_const c x hx (g c) (hg_mem c)⟩
    have h2k_zero : ∀ x : Fin r → ZMod (2 * k), (2 * k) • x = 0 := fun x ↦ by
      ext i; simp [nsmul_eq_mul]
    have hSc_le_pred : ∀ c ∈ (Finset.univ : Finset (Fin r → ZMod 2)),
        (modTwoFiber k r S c).card ≤ 2 * k - 1 := by
      intro c _
      have hnot_c : ¬ HasZeroSumSubseq (2 * k) (modTwoFiber k r S c) :=
        fun h ↦ hSnot (h.mono (Multiset.filter_le _ S))
      have hle := seqMult_le_pred_of_not_hasZeroSumSubseq (by omega) (h2k_zero (g c)) hnot_c
      rwa [hSc_rep c, seqMult_replicate_self] at hle
    have hSc_card_eq : ∀ c, (modTwoFiber k r S c).card = 2 * k - 1 := by
      have hsum_Sc : ∑ c : Fin r → ZMod 2, (modTwoFiber k r S c).card = S.card := by
        rw [← card_finset_sum_multiset, sum_modTwoFiber]
      have hsum_eq :
          ∑ c : Fin r → ZMod 2, (modTwoFiber k r S c).card = ∑ _ : Fin r → ZMod 2, (2 * k - 1) := by
        rw [hsum_Sc, hScard]; simp
      exact fun c ↦ (Finset.sum_eq_sum_iff_of_le hSc_le_pred).mp hsum_eq c (Finset.mem_univ c)
    let T : Multiset (Fin r → ZMod (2 * k)) :=
      (Finset.univ : Finset (Fin r → ZMod 2)).val.map g
    refine ⟨T, Finset.univ.nodup.map hg_inj, ?_⟩
    have hT_sum : T = ∑ c : Fin r → ZMod 2, ({g c} : Multiset (Fin r → ZMod (2 * k))) := by
      change T = ((Finset.univ : Finset (Fin r → ZMod 2)).val.map fun c ↦ {g c}).sum
      rw [← Multiset.sum_map_singleton T, Multiset.map_map]; rfl
    rw [hT_sum, nsmul_finset_sum_multiset, ← sum_modTwoFiber k r S]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Multiset.nsmul_singleton, hSc_rep c, hSc_card_eq c]

private lemma two_pow_induction (r b : ℕ) :
    (∀ S : Multiset (Fin r → ZMod (2 ^ (b + 1))),
      2 ^ r * (2 ^ (b + 1) - 1) + 1 ≤ S.card → HasZeroSumSubseq (2 ^ (b + 1)) S) ∧
    (∀ S : Multiset (Fin r → ZMod (2 ^ (b + 1))),
      S.card = 2 ^ r * (2 ^ (b + 1) - 1) → ¬ HasZeroSumSubseq (2 ^ (b + 1)) S →
      ∃ T : Multiset (Fin r → ZMod (2 ^ (b + 1))),
        T.Nodup ∧ S = (2 ^ (b + 1) - 1) • T) := by
  induction b with
  | zero => simpa using two_pow_base_step r
  | succ b ih =>
    have hk : 2 ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
    rw [pow_succ' 2 (b + 1)]
    exact two_pow_inductive_step hk ih.1 ih.2

/-- For every `r ≥ 1`, `a ≥ 1`, and `n = 2 ^ a`, the group `Fin r → ZMod n` has
`egzConstant (Fin r → ZMod n) = 2 ^ r * (n - 1) + 1` and satisfies `HasPropertyD`. -/
theorem egzConstant_and_hasPropertyD_of_eq_two_pow {r a n : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hn : n = 2 ^ a) :
    egzConstant (Fin r → ZMod n) = 2 ^ r * (n - 1) + 1 ∧
      HasPropertyD (Fin r → ZMod n) := by
  have hb : a = (a - 1) + 1 := by omega
  rw [hb] at hn
  subst hn
  have hn2 : 2 ≤ 2 ^ ((a - 1) + 1) :=
    Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
  have hn1 : 1 ≤ 2 ^ ((a - 1) + 1) := Nat.one_le_of_lt hn2
  rcases two_pow_induction r (a - 1) with ⟨hI, hII⟩
  have hegz :
      egzConstant (Fin r → ZMod (2 ^ ((a - 1) + 1))) = 2 ^ r * (2 ^ ((a - 1) + 1) - 1) + 1 :=
    le_antisymm ((egzConstant_pi_zmod_le_iff hn1 hr).mpr hI)
      (two_pow_mul_pred_add_one_le_egzConstant hn2 hr)
  refine ⟨hegz, ?_⟩
  rw [hasPropertyD_pi_zmod_iff hn1 hr]
  intro S hScard hSnot
  rw [hegz, Nat.add_sub_cancel] at hScard
  rcases hII S hScard hSnot with ⟨T, -, hST⟩
  exact ⟨T, hST⟩

/-- For every `r ≥ 1`, `a ≥ 1`, and `n = 2 ^ a`, the Erdős--Ginzburg--Ziv constant of
`Fin r → ZMod n` equals `2 ^ r * (n - 1) + 1`. -/
theorem egzConstant_of_eq_two_pow {r a n : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hn : n = 2 ^ a) :
    egzConstant (Fin r → ZMod n) = 2 ^ r * (n - 1) + 1 :=
  (egzConstant_and_hasPropertyD_of_eq_two_pow hr ha hn).1

/-- For every `r ≥ 1`, `a ≥ 1`, and `n = 2 ^ a`, the group `Fin r → ZMod n` satisfies
`HasPropertyD`. -/
theorem hasPropertyD_of_eq_two_pow {r a n : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hn : n = 2 ^ a) :
    HasPropertyD (Fin r → ZMod n) :=
  (egzConstant_and_hasPropertyD_of_eq_two_pow hr ha hn).2

/-- For every `r ≥ 1`, `a ≥ 1`, and `n = 2 ^ a`, the group `Fin r → ZMod n` has
`etaConstant (Fin r → ZMod n) = (2 ^ r - 1) * (n - 1) + 1` and satisfies `HasPropertyC`. -/
theorem etaConstant_and_hasPropertyC_of_eq_two_pow {r a n : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hn : n = 2 ^ a) :
    etaConstant (Fin r → ZMod n) = (2 ^ r - 1) * (n - 1) + 1 ∧
      HasPropertyC (Fin r → ZMod n) := by
  have hn2 : 2 ≤ n := hn ▸ Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) ha
  have heven : Even n := by rw [hn, even_iff_two_dvd]; exact dvd_pow_self 2 (by omega)
  have : NeZero n := ⟨by omega⟩
  have hexp : AddMonoid.exponent (Fin r → ZMod n) = n := exponent_pi_zmod (by omega) hr
  have hD : HasPropertyD (Fin r → ZMod n) := hasPropertyD_of_eq_two_pow hr ha hn
  have hC : HasPropertyC (Fin r → ZMod n) := hD.hasPropertyC (hexp.symm ▸ hn2)
  exact ⟨etaConstant_eq_of_hasPropertyC hn2 heven hr hC, hC⟩

/-- For every `r ≥ 1`, `a ≥ 1`, and `n = 2 ^ a`, the short zero-sum constant of `Fin r → ZMod n`
equals `(2 ^ r - 1) * (n - 1) + 1`. -/
theorem etaConstant_of_eq_two_pow {r a n : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hn : n = 2 ^ a) :
    etaConstant (Fin r → ZMod n) = (2 ^ r - 1) * (n - 1) + 1 :=
  (etaConstant_and_hasPropertyC_of_eq_two_pow hr ha hn).1

/-- For every `r ≥ 1`, `a ≥ 1`, and `n = 2 ^ a`, the group `Fin r → ZMod n` satisfies
`HasPropertyC`. -/
theorem hasPropertyC_of_eq_two_pow {r a n : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hn : n = 2 ^ a) :
    HasPropertyC (Fin r → ZMod n) :=
  (etaConstant_and_hasPropertyC_of_eq_two_pow hr ha hn).2

end Papers.arxiv_2610_25271
