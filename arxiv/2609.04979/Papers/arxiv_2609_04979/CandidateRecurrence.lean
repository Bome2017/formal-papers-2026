module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, Louxin Zhang, "A Short
   Combinatorial Proof of the Pons-Batle Identity for Counting Tree-Child Networks",
   arXiv:2609.04979, https://arxiv.org/abs/2609.04979v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04979.KernelCombinatorics
public import Papers.arxiv_2609_04979.LeafCounting
public import Papers.arxiv_2609_04979.RootSplitRecurrence

/-!
# Candidate Sequences and Recurrence for Non-Free Leaf Counts

Formalizes Section 6 (Definition `def:cand`, Lemma `lem:twomark` / `eq:twomark`, and Proposition
`prop:candidate` / `eq:candrec`) of Yu and Zhang (`arXiv:2609.04979`).

## Main declarations

- `candD`, `candU`, `candPhi`: candidate sequences `D(n, k)`, `U(n, k)`, and `Φ(n, k)`
  (Definition `def:cand`).
- `candD_recurrence`: two-mark recurrence for `D(n, k)` (Lemma `lem:twomark` / `eq:twomark`).
- `candPhi_recurrence`: recurrence for `Φ(n, k)` matching `H(n, k)` (Proposition `prop:candidate` /
  `eq:candrec`).
-/

public section

namespace Papers.arxiv_2609_04979

open Finset

/-! ### 1. Candidate Definitions (`def:cand`) -/

/-- Candidate sequence `D(n, k) = (n - k)(n - k + 1) a_{n, k-1}` (`0` when `k = 0`). -/
noncomputable def candD (n k : ℕ) : ℕ :=
  if k = 0 then 0 else (n - k) * (n - k + 1) * tcCount n (k - 1)

@[simp] theorem candD_zero (n : ℕ) : candD n 0 = 0 := by
  simp [candD]

@[simp] theorem candD_succ (n k : ℕ) :
    candD n (k + 1) = (n - (k + 1)) * (n - k) * tcCount n k := by
  rcases lt_or_ge k n with hkn | hkn
  · rw [candD]; simp [show n - (k + 1) + 1 = n - k by omega]
  · rw [candD]; simp [Nat.sub_eq_zero_of_le (by omega : n ≤ k + 1)]

theorem candD_eq_zero_of_le {n k : ℕ} (h : n ≤ k) : candD n k = 0 := by
  cases k with
  | zero => exact candD_zero n
  | succ k => simp [candD, Nat.sub_eq_zero_of_le h]

/-- Candidate sequence `U(n, k) = (n - k) a_{n, k}`. -/
noncomputable def candU (n k : ℕ) : ℕ :=
  (n - k) * tcCount n k

theorem candU_eq_zero_of_le {n k : ℕ} (h : n ≤ k) : candU n k = 0 := by
  simp [candU, Nat.sub_eq_zero_of_le h]

/-- Candidate sequence `Φ(n, k) = k a_{n, k} + D(n, k)`. -/
noncomputable def candPhi (n k : ℕ) : ℕ :=
  k * tcCount n k + candD n k

@[simp] theorem candPhi_zero (n : ℕ) : candPhi n 0 = 0 := by
  simp [candPhi]

theorem candPhi_eq_zero_of_le {n k : ℕ} (h : n ≤ k) : candPhi n k = 0 := by
  rw [candPhi, tcCount_eq_zero_of_le h, candD_eq_zero_of_le h, mul_zero, add_zero]

theorem countHIdentity_iff_eq_candPhi (n k : ℕ) :
    CountHIdentity n k ↔ countH n k = candPhi n k := by
  rw [countHIdentity_def, candPhi, candD]
  cases k <;> simp

/-! ### 2. Binomial and Algebraic Identities -/

private theorem succ_mul_choose_eq' (t r : ℕ) :
    (r + 1) * Nat.choose t (r + 1) = (t - r) * Nat.choose t r := by
  induction t generalizing r with
  | zero => simp
  | succ t ih =>
    cases r with
    | zero => simp
    | succ r =>
      rcases le_or_gt (r + 1) t with hrt | hrt
      · have htr : t - r = (t - (r + 1)) + 1 := by omega
        calc (r + 2) * Nat.choose (t + 1) (r + 2)
            = (r + 1) * Nat.choose t (r + 1) + Nat.choose t (r + 1) +
                (r + 2) * Nat.choose t (r + 2) := by
              rw [Nat.choose_succ_succ]; ring
          _ = (t - r) * Nat.choose t r + Nat.choose t (r + 1) +
                (t - (r + 1)) * Nat.choose t (r + 1) := by
              rw [ih r, ih (r + 1)]
          _ = (t - r) * (Nat.choose t r + Nat.choose t (r + 1)) := by
              rw [htr]; ring
          _ = ((t + 1) - (r + 1)) * Nat.choose (t + 1) (r + 1) := by
              rw [← Nat.choose_succ_succ, show t + 1 - (r + 1) = t - r by omega]
      · have h1 : Nat.choose (t + 1) (r + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : t + 1 - (r + 1) = 0 := by omega
        rw [h1, h2, mul_zero, zero_mul]

private theorem sub_mul_choose_succ (t r : ℕ) :
    (t + 1 - r) * Nat.choose (t + 1) r = (t + 1) * Nat.choose t r := by
  cases r with
  | zero => simp
  | succ r =>
    rw [show t + 1 - (r + 1) = t - r by omega]
    rcases le_or_gt r t with hrt | hrt
    · calc (t - r) * Nat.choose (t + 1) (r + 1)
          = (t - r) * Nat.choose t r + (t - r) * Nat.choose t (r + 1) := by
            rw [Nat.choose_succ_succ, mul_add]
        _ = (r + 1) * Nat.choose t (r + 1) + (t - r) * Nat.choose t (r + 1) := by
            rw [succ_mul_choose_eq']
        _ = (r + 1 + (t - r)) * Nat.choose t (r + 1) := by ring
        _ = (t + 1) * Nat.choose t (r + 1) := by rw [show r + 1 + (t - r) = t + 1 by omega]
    · have h1 : Nat.choose (t + 1) (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : Nat.choose t (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h1, h2, mul_zero, mul_zero]

private theorem choose_two_mark_id (t r : ℕ) :
    (t + 1 - r) * (t - r) * Nat.choose (t + 1) r = t * (t + 1) * Nat.choose (t - 1) r := by
  cases t with
  | zero =>
    simp only [Nat.zero_sub, Nat.zero_mul, mul_zero]
  | succ t =>
    calc (t + 2 - r) * (t + 1 - r) * Nat.choose (t + 2) r
        = (t + 1 - r) * ((t + 2 - r) * Nat.choose (t + 2) r) := by ring
      _ = (t + 1 - r) * ((t + 2) * Nat.choose (t + 1) r) := by
          rw [sub_mul_choose_succ (t + 1) r]
      _ = (t + 2) * ((t + 1 - r) * Nat.choose (t + 1) r) := by ring
      _ = (t + 2) * ((t + 1) * Nat.choose t r) := by
          rw [sub_mul_choose_succ t r]
      _ = (t + 1) * (t + 2) * Nat.choose t r := by ring

private theorem nat_two_mark_split {x : ℕ} (hx : 1 ≤ x) (y : ℕ) :
    (x + y - 1) * (x + y) = x * (x - 1) + y * (y - 1) + 2 * x * y := by
  obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le' hx
  cases y with
  | zero => simp; ring
  | succ y' =>
    rw [show x' + 1 + (y' + 1) - 1 = x' + y' + 1 by omega]
    simp only [Nat.add_sub_cancel]
    ring

/-! ### 3. Extending `eq:formB` to All `k : ℕ` -/

private theorem tcCount_recurrence_all {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    2 * tcCount n k = ∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
      kernelK0 n m (n - m) i j (k - i - j) * tcCount m i * tcCount (n - m) j := by
  rcases lt_or_ge k n with hkn | hkn
  · exact rootSplit_recurrence hn hkn
  · rw [tcCount_eq_zero_of_le hkn, mul_zero]
    symm; refine sum_eq_zero fun m hm ↦ sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ ?_
    rw [mem_Icc] at hm; rw [mem_range] at hi hj
    rcases le_or_gt m i with hmi | hmi
    · simp [tcCount_eq_zero_of_le hmi]
    · rcases le_or_gt (n - m) j with hpj | hpj
      · simp [tcCount_eq_zero_of_le hpj]
      · have hlt : n - m - j < k - i - j := by omega
        simp [kernelK0_def, Nat.choose_eq_zero_of_lt hlt]

/-! ### 4. Two-Mark Recurrence (`lem:twomark` / `eq:twomark`) -/

/-- Lemma `lem:twomark` (`eq:twomark`): two-mark recurrence for `D(n, k)` for all `n ≥ 2` and
`k ≥ 1`. -/
theorem candD_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    2 * candD n k = ∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
      (kernelK1 n m (n - m) i j (k - i - j) * candD m i * tcCount (n - m) j +
       kernelK2 n m (n - m) i j (k - i - j) * tcCount m i * candD (n - m) j +
       kernelK3 n m (n - m) i j (k - i - j) * candU m i * tcCount (n - m) j) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hrec := tcCount_recurrence_all hn k'
  calc 2 * candD n (k' + 1)
      = (n - (k' + 1)) * (n - k') * (2 * tcCount n k') := by
        rw [candD_succ]; ring
    _ = ∑ m ∈ Icc 1 (n - 1), ∑ α ∈ range (k' + 1), ∑ β ∈ range (k' + 1 - α),
          kernelK0 n m (n - m) α β (k' - α - β) * tcCount m α * tcCount (n - m) β *
            ((n - (k' + 1)) * (n - k')) := by
        rw [hrec, mul_sum]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun α _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun β _ ↦ ?_
        ring
    _ = ∑ m ∈ Icc 1 (n - 1), ∑ α ∈ range (k' + 1), ∑ β ∈ range (k' + 1 - α),
          (kernelK0 n m (n - m) α β (k' - α - β) * tcCount m α * tcCount (n - m) β *
            ((m - α) * (m - α - 1)) +
           kernelK0 n m (n - m) α β (k' - α - β) * tcCount m α * tcCount (n - m) β *
            ((n - m - β - (k' - α - β)) * (n - m - β - (k' - α - β) - 1)) +
           kernelK0 n m (n - m) α β (k' - α - β) * tcCount m α * tcCount (n - m) β *
            (2 * (m - α) * (n - m - β - (k' - α - β)))) := by
        refine sum_congr rfl fun m hm ↦ sum_congr rfl fun α hα ↦ sum_congr rfl fun β hβ ↦ ?_
        rw [mem_Icc] at hm; rw [mem_range] at hα hβ
        by_cases hzero : tcCount m α = 0 ∨ tcCount (n - m) β = 0 ∨
            Nat.choose (n - m - β) (k' - α - β) = 0
        · rcases hzero with h | h | h <;> simp [kernelK0_def, h]
        · push Not at hzero
          have ham : α < m := Nat.lt_of_not_ge fun h ↦ hzero.1 (tcCount_eq_zero_of_le h)
          have hbp : β < n - m := Nat.lt_of_not_ge fun h ↦ hzero.2.1 (tcCount_eq_zero_of_le h)
          have hrp : k' - α - β ≤ n - m - β :=
            Nat.le_of_not_lt fun h ↦ hzero.2.2 (Nat.choose_eq_zero_of_lt h)
          have hsum : (m - α) + (n - m - β - (k' - α - β)) = n - k' := by omega
          have hsub : n - (k' + 1) = n - k' - 1 := by omega
          rw [hsub, ← hsum, nat_two_mark_split (by omega : 1 ≤ m - α)]
          ring
    _ = (∑ m ∈ Icc 1 (n - 1), ∑ α ∈ range (k' + 1), ∑ β ∈ range (k' + 1 - α),
          kernelK0 n m (n - m) α β (k' - α - β) * tcCount m α * tcCount (n - m) β *
            ((m - α) * (m - α - 1))) +
        (∑ m ∈ Icc 1 (n - 1), ∑ α ∈ range (k' + 1), ∑ β ∈ range (k' + 1 - α),
          kernelK0 n m (n - m) α β (k' - α - β) * tcCount m α * tcCount (n - m) β *
            ((n - m - β - (k' - α - β)) * (n - m - β - (k' - α - β) - 1))) +
        (∑ m ∈ Icc 1 (n - 1), ∑ α ∈ range (k' + 1), ∑ β ∈ range (k' + 1 - α),
          kernelK0 n m (n - m) α β (k' - α - β) * tcCount m α * tcCount (n - m) β *
            (2 * (m - α) * (n - m - β - (k' - α - β)))) := by
        simp only [sum_add_distrib]
    _ = (∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k' + 2), ∑ j ∈ range (k' + 2 - i),
          kernelK1 n m (n - m) i j (k' + 1 - i - j) * candD m i * tcCount (n - m) j) +
        (∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k' + 2), ∑ j ∈ range (k' + 2 - i),
          kernelK2 n m (n - m) i j (k' + 1 - i - j) * tcCount m i * candD (n - m) j) +
        (∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k' + 2), ∑ j ∈ range (k' + 2 - i),
          kernelK3 n m (n - m) i j (k' + 1 - i - j) * candU m i * tcCount (n - m) j) := by
        congr 1
        · congr 1
          · -- Term 1: `i = α + 1, j = β, c = r`
            refine sum_congr rfl fun m hm ↦ ?_
            rw [mem_Icc] at hm
            rw [sum_range_succ' (fun i ↦ ∑ j ∈ range (k' + 2 - i),
              kernelK1 n m (n - m) i j (k' + 1 - i - j) * candD m i * tcCount (n - m) j) (k' + 1)]
            have h0 : (∑ j ∈ range (k' + 2 - 0),
                kernelK1 n m (n - m) 0 j (k' + 1 - 0 - j) * candD m 0 * tcCount (n - m) j) = 0 :=
              sum_eq_zero fun _ _ ↦ by simp
            rw [h0, add_zero]
            refine sum_congr rfl fun α hα ↦ ?_
            rw [mem_range] at hα
            rw [show k' + 2 - (α + 1) = k' + 1 - α by omega]
            refine sum_congr rfl fun β hβ ↦ ?_
            rw [mem_range] at hβ
            rw [show k' + 1 - (α + 1) - β = k' - α - β by omega, candD_succ,
              kernelK0_def, kernelK1_def,
              show 2 * m + (α + 1) - 2 = 2 * m + α - 1 by omega,
              show m - (α + 1) = m - α - 1 by omega]
            ring
          · -- Term 2: `i = α, j = β + 1, c = r`
            refine sum_congr rfl fun m _ ↦ ?_
            rw [sum_range_succ (fun i ↦ ∑ j ∈ range (k' + 2 - i),
              kernelK2 n m (n - m) i j (k' + 1 - i - j) * tcCount m i *
                candD (n - m) j) (k' + 1)]
            have hlast : (∑ j ∈ range (k' + 2 - (k' + 1)),
                kernelK2 n m (n - m) (k' + 1) j (k' + 1 - (k' + 1) - j) *
                  tcCount m (k' + 1) * candD (n - m) j) = 0 := by
              rw [show k' + 2 - (k' + 1) = 1 by omega, sum_range_one]
              simp
            rw [hlast, add_zero]
            refine sum_congr rfl fun α hα ↦ ?_
            rw [mem_range] at hα
            rw [show k' + 2 - α = (k' + 1 - α) + 1 by omega,
              sum_range_succ' (fun j ↦ kernelK2 n m (n - m) α j (k' + 1 - α - j) *
                tcCount m α * candD (n - m) j) (k' + 1 - α)]
            simp only [candD_zero, mul_zero, add_zero]
            refine sum_congr rfl fun β hβ ↦ ?_
            rw [mem_range] at hβ
            rw [show k' + 1 - α - (β + 1) = k' - α - β by omega, candD_succ,
              kernelK0_def, kernelK2_def,
              show n - m - (β + 1) - 1 = n - m - β - 1 - 1 by omega,
              show n - m - (β + 1) = n - m - β - 1 by omega]
            rcases eq_or_ne (n - m - β) 0 with hu | hu
            · have hle : n - m ≤ β := by omega
              simp [tcCount_eq_zero_of_le hle]
            · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hu)
              have ht' : n - m - β = t + 1 := by omega
              rw [ht', show t + 1 - 1 - 1 = t - 1 by omega, show t + 1 - 1 = t by omega,
                show t + 1 - (k' - α - β) - 1 = t - (k' - α - β) by omega]
              have hch := choose_two_mark_id t (k' - α - β)
              calc Nat.choose n m * 2 ^ (k' - α - β) * Nat.choose (t + 1) (k' - α - β) *
                    (2 * m + α - 1).ascFactorial (k' - α - β) * tcCount m α *
                    tcCount (n - m) β * ((t + 1 - (k' - α - β)) * (t - (k' - α - β)))
                  = Nat.choose n m * 2 ^ (k' - α - β) *
                      ((t + 1 - (k' - α - β)) * (t - (k' - α - β)) *
                        Nat.choose (t + 1) (k' - α - β)) *
                      (2 * m + α - 1).ascFactorial (k' - α - β) *
                      tcCount m α * tcCount (n - m) β := by ring
                _ = Nat.choose n m * 2 ^ (k' - α - β) *
                      (t * (t + 1) * Nat.choose (t - 1) (k' - α - β)) *
                      (2 * m + α - 1).ascFactorial (k' - α - β) *
                      tcCount m α * tcCount (n - m) β := by rw [hch]
                _ = Nat.choose n m * 2 ^ (k' - α - β) * Nat.choose (t - 1) (k' - α - β) *
                      (2 * m + α - 1).ascFactorial (k' - α - β) * tcCount m α *
                      (t * (t + 1) * tcCount (n - m) β) := by ring
        · -- Term 3: `i = α, j = β, c = r + 1`
          refine sum_congr rfl fun m _ ↦ ?_
          rw [sum_range_succ (fun i ↦ ∑ j ∈ range (k' + 2 - i),
            kernelK3 n m (n - m) i j (k' + 1 - i - j) * candU m i * tcCount (n - m) j) (k' + 1)]
          have hlast : (∑ j ∈ range (k' + 2 - (k' + 1)),
              kernelK3 n m (n - m) (k' + 1) j (k' + 1 - (k' + 1) - j) *
                candU m (k' + 1) * tcCount (n - m) j) = 0 := by
            rw [show k' + 2 - (k' + 1) = 1 by omega, sum_range_one]
            simp
          rw [hlast, add_zero]
          refine sum_congr rfl fun α hα ↦ ?_
          rw [mem_range] at hα
          rw [show k' + 2 - α = (k' + 1 - α) + 1 by omega,
            sum_range_succ (fun j ↦ kernelK3 n m (n - m) α j (k' + 1 - α - j) *
              candU m α * tcCount (n - m) j) (k' + 1 - α)]
          have h0 : kernelK3 n m (n - m) α (k' + 1 - α) (k' + 1 - α - (k' + 1 - α)) *
              candU m α * tcCount (n - m) (k' + 1 - α) = 0 := by
            rw [Nat.sub_self, kernelK3_zero, zero_mul, zero_mul]
          rw [h0, add_zero]
          refine sum_congr rfl fun β hβ ↦ ?_
          rw [mem_range] at hβ
          rw [show k' + 1 - α - β = (k' - α - β) + 1 by omega,
            kernelK0_def, kernelK3_succ, candU]
          have hch := succ_mul_choose_eq' (n - m - β) (k' - α - β)
          calc Nat.choose n m * 2 ^ (k' - α - β) * Nat.choose (n - m - β) (k' - α - β) *
                (2 * m + α - 1).ascFactorial (k' - α - β) * tcCount m α * tcCount (n - m) β *
                (2 * (m - α) * (n - m - β - (k' - α - β)))
              = Nat.choose n m * 2 ^ ((k' - α - β) + 1) *
                  ((n - m - β - (k' - α - β)) * Nat.choose (n - m - β) (k' - α - β)) *
                  (2 * m + α - 1).ascFactorial (k' - α - β) *
                  ((m - α) * tcCount m α) * tcCount (n - m) β := by
                rw [pow_succ]; ring
            _ = Nat.choose n m * 2 ^ ((k' - α - β) + 1) *
                  (((k' - α - β) + 1) * Nat.choose (n - m - β) ((k' - α - β) + 1)) *
                  (2 * m + α - 1).ascFactorial (k' - α - β) *
                  ((m - α) * tcCount m α) * tcCount (n - m) β := by rw [← hch]
            _ = Nat.choose n m * 2 ^ ((k' - α - β) + 1) *
                  Nat.choose (n - m - β) ((k' - α - β) + 1) * ((k' - α - β) + 1) *
                  (2 * m + α - 1).ascFactorial (k' - α - β) *
                  ((m - α) * tcCount m α) * tcCount (n - m) β := by ring
    _ = ∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k' + 2), ∑ j ∈ range (k' + 2 - i),
          (kernelK1 n m (n - m) i j (k' + 1 - i - j) * candD m i * tcCount (n - m) j +
           kernelK2 n m (n - m) i j (k' + 1 - i - j) * tcCount m i * candD (n - m) j +
           kernelK3 n m (n - m) i j (k' + 1 - i - j) * candU m i * tcCount (n - m) j) := by
        simp only [sum_add_distrib]

/-! ### 5. Recurrence for `Φ(n, k)` (`prop:candidate` / `eq:candrec`) -/

/-- Proposition `prop:candidate` (`eq:candrec`): recurrence for `Φ(n, k)` matching `H(n, k)` for
all `n ≥ 2` and `0 ≤ k < n`. -/
theorem candPhi_recurrence {n k : ℕ} (hn : 2 ≤ n) (_hk : k < n) :
    2 * candPhi n k = ∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
      (kernelK1 n m (n - m) i j (k - i - j) * candPhi m i * tcCount (n - m) j +
       kernelK2 n m (n - m) i j (k - i - j) * tcCount m i * candPhi (n - m) j +
       (m * kernelK3 n m (n - m) i j (k - i - j) +
         (n - m) * kernelK4 n m (n - m) i j (k - i - j)) *
         tcCount m i * tcCount (n - m) j) := by
  cases k with
  | zero =>
    simp only [candPhi_zero, mul_zero, zero_add, range_one, sum_singleton, Nat.sub_zero,
      kernelK3_zero, kernelK4_zero]
    symm; exact sum_eq_zero fun _ _ ↦ by simp
  | succ k' =>
    have hform := tcCount_recurrence_all hn (k' + 1)
    have hD := candD_recurrence hn (by omega : 1 ≤ k' + 1)
    have hk_form : 2 * ((k' + 1) * tcCount n (k' + 1)) =
        ∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k' + 2), ∑ j ∈ range (k' + 2 - i),
          (i + j + (k' + 1 - i - j)) *
            (kernelK0 n m (n - m) i j (k' + 1 - i - j) * tcCount m i * tcCount (n - m) j) := by
      rw [show 2 * ((k' + 1) * tcCount n (k' + 1)) = (k' + 1) * (2 * tcCount n (k' + 1)) by ring,
        hform, mul_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
      rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_range] at hi hj
      rw [show i + j + (k' + 1 - i - j) = k' + 1 by omega]
    calc 2 * candPhi n (k' + 1)
        = 2 * ((k' + 1) * tcCount n (k' + 1)) + 2 * candD n (k' + 1) := by
          rw [candPhi, mul_add]
      _ = ∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k' + 2), ∑ j ∈ range (k' + 2 - i),
            ((i + j + (k' + 1 - i - j)) *
              (kernelK0 n m (n - m) i j (k' + 1 - i - j) * tcCount m i * tcCount (n - m) j) +
             (kernelK1 n m (n - m) i j (k' + 1 - i - j) * candD m i * tcCount (n - m) j +
              kernelK2 n m (n - m) i j (k' + 1 - i - j) * tcCount m i * candD (n - m) j +
              kernelK3 n m (n - m) i j (k' + 1 - i - j) * candU m i * tcCount (n - m) j)) := by
          rw [hk_form, hD, ← sum_add_distrib]
          refine sum_congr rfl fun m _ ↦ by
            rw [← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
            rw [← sum_add_distrib]
      _ = ∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k' + 2), ∑ j ∈ range (k' + 2 - i),
            (kernelK1 n m (n - m) i j (k' + 1 - i - j) * candPhi m i * tcCount (n - m) j +
             kernelK2 n m (n - m) i j (k' + 1 - i - j) * tcCount m i * candPhi (n - m) j +
             (m * kernelK3 n m (n - m) i j (k' + 1 - i - j) +
               (n - m) * kernelK4 n m (n - m) i j (k' + 1 - i - j)) *
               tcCount m i * tcCount (n - m) j) := by
          refine sum_congr rfl fun m hm ↦ sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
          rw [mem_Icc] at hm
          rcases le_or_gt m i with hmi | hmi
          · simp [tcCount_eq_zero_of_le hmi, candD_eq_zero_of_le hmi, candU_eq_zero_of_le hmi,
              candPhi_eq_zero_of_le hmi]
          · rcases le_or_gt (n - m) j with hpj | hpj
            · simp [tcCount_eq_zero_of_le hpj, candD_eq_zero_of_le hpj, candPhi_eq_zero_of_le hpj]
            · set c := k' + 1 - i - j
              set K0 := kernelK0 n m (n - m) i j c
              set K1 := kernelK1 n m (n - m) i j c
              set K2 := kernelK2 n m (n - m) i j c
              set K3 := kernelK3 n m (n - m) i j c
              set K4 := kernelK4 n m (n - m) i j c
              have hK01 : K0 = K1 + K3 := kernelK0_eq_K1_add_K3 (by omega)
              have hK02 : K0 = K2 + K4 := kernelK0_eq_K2_add_K4 hpj
              have hcK0 : c * K0 = (n - m - j) * K4 := mul_kernelK0_eq_mul_K4 n m (n - m) i j c
              have hm_eq : i + (m - i) = m := by omega
              have hp_eq : j + (n - m - j) = n - m := by omega
              have h1 : i * K0 + K3 * (m - i) = i * K1 + m * K3 :=
                calc i * K0 + K3 * (m - i)
                    = i * (K1 + K3) + K3 * (m - i) := by rw [hK01]
                  _ = i * K1 + (i + (m - i)) * K3 := by ring
                  _ = i * K1 + m * K3 := by rw [hm_eq]
              have h2 : j * K0 + c * K0 = j * K2 + (n - m) * K4 :=
                calc j * K0 + c * K0
                    = j * K0 + (n - m - j) * K4 := by rw [hcK0]
                  _ = j * (K2 + K4) + (n - m - j) * K4 := by rw [hK02]
                  _ = j * K2 + (j + (n - m - j)) * K4 := by ring
                  _ = j * K2 + (n - m) * K4 := by rw [hp_eq]
              rw [candPhi, candPhi, candU]
              calc (i + j + c) * (K0 * tcCount m i * tcCount (n - m) j) +
                    (K1 * candD m i * tcCount (n - m) j +
                     K2 * tcCount m i * candD (n - m) j +
                     K3 * ((m - i) * tcCount m i) * tcCount (n - m) j)
                  = ((i * K0 + K3 * (m - i)) * tcCount m i + K1 * candD m i) *
                        tcCount (n - m) j +
                      ((j * K0 + c * K0) * tcCount (n - m) j + K2 * candD (n - m) j) *
                        tcCount m i := by ring
                _ = ((i * K1 + m * K3) * tcCount m i + K1 * candD m i) * tcCount (n - m) j +
                      ((j * K2 + (n - m) * K4) * tcCount (n - m) j + K2 * candD (n - m) j) *
                        tcCount m i := by rw [h1, h2]
                _ = K1 * (i * tcCount m i + candD m i) * tcCount (n - m) j +
                      K2 * tcCount m i * (j * tcCount (n - m) j + candD (n - m) j) +
                      (m * K3 + (n - m) * K4) * tcCount m i * tcCount (n - m) j := by ring

end Papers.arxiv_2609_04979
