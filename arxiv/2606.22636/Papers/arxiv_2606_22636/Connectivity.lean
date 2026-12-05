module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Qian Qin, Guanyang Wang,
   "Spectral Gap for the Binary Fixed-Margin Swap Chain", arXiv:2606.22636,
   https://arxiv.org/abs/2606.22636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22636.Defs
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.DisjointDecomposition

/-!
# Swap Connectivity, Chain Primitivity, and Sharpness of the Spectral Gap Bound

This module establishes three foundational results for the binary fixed-margin swap and two-row
heat-bath Markov chains on `FixedMarginSpace r c`:

1. **Swap connectivity (Ryser's theorem)**: any two binary matrices with the same row and column
   sums are connected by a finite sequence of `2 × 2` checkerboard swap moves (`swapReachable_all`).
2. **Irreducibility, aperiodicity, and primitivity**: the non-lazy swap chain is irreducible, and
   both the lazy swap chain and the two-row heat-bath chain are irreducible, aperiodic, and
   primitive on every nonempty fixed-margin space (`isIrreducible_nonLazySwapMatrix`,
   `isPrimitive_lazySwapMatrix`, `isPrimitive_heatBathMatrix`).
3. **Sharpness of the spectral gap bound**: for the `m × n` margins with `r₁ = r₂ = c₁ = c₂ = 1`
   and all other margins zero, the fixed-margin space has cardinality `2` and the lazy swap chain
   has exact spectral gap `((m.choose 2)⁻¹ * (n.choose 2)⁻¹)` (`spectralGap_lazySwapMatrix_sharp`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_22636

open Finset Matrix ProbabilityTheory

/-! ## Swap-Step Reachability -/

/-- Reachability by a finite sequence of `2 × 2` checkerboard swap moves on
`FixedMarginSpace r c`. -/
inductive SwapReachable {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ} :
    FixedMarginSpace r c → FixedMarginSpace r c → Prop
  | refl (X : FixedMarginSpace r c) : SwapReachable X X
  | step {X Y Z : FixedMarginSpace r c} (θ : IndexPair m) (φ : IndexPair n)
      (h : swapMove θ φ X = Y) (hYZ : SwapReachable Y Z) : SwapReachable X Z

/-- A single swap move gives a one-step `SwapReachable` relation. -/
theorem SwapReachable.single {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {X Y : FixedMarginSpace r c} (θ : IndexPair m) (φ : IndexPair n)
    (h : swapMove θ φ X = Y) : SwapReachable X Y :=
  SwapReachable.step θ φ h (SwapReachable.refl Y)

/-- `SwapReachable` is transitive. -/
theorem SwapReachable.trans {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {X Y Z : FixedMarginSpace r c} (hXY : SwapReachable X Y) (hYZ : SwapReachable Y Z) :
    SwapReachable X Z := by
  induction hXY with
  | refl _ => exact hYZ
  | step θ φ h _ ih => exact SwapReachable.step θ φ h (ih hYZ)

/-- `SwapReachable` is symmetric, because each swap move is an involution. -/
theorem SwapReachable.symm {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {X Y : FixedMarginSpace r c} (hXY : SwapReachable X Y) : SwapReachable Y X := by
  induction hXY with
  | refl X => exact SwapReachable.refl X
  | step θ φ h _ ih =>
    exact ih.trans (SwapReachable.single θ φ ((swapMove_eq_iff θ φ _ _).mp h))

/-! ## Ryser's Swap Connectivity Theorem -/

/-- Hamming distance between two `m × n` binary matrices. -/
private def hammingDist {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, if X i j ≠ Y i j then 1 else 0

private theorem hammingDist_comm {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) Bool) :
    hammingDist X Y = hammingDist Y X := by
  unfold hammingDist
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : X i j = Y i j <;> simp [h, Ne.symm]

private theorem exists_false_true_of_sum_eq {α : Type*} [Fintype α] {f g : α → Bool}
    (hsum : (∑ x : α, if f x then 1 else 0) = ∑ x : α, if g x then 1 else 0)
    {a : α} (hf : f a = true) (hg : g a = false) :
    ∃ b : α, f b = false ∧ g b = true := by
  by_contra h
  push Not at h
  have hle : ∀ x ∈ (Finset.univ : Finset α),
      (if g x then 1 else 0) ≤ (if f x then 1 else 0) := by
    intro x _
    cases hfx : f x <;> cases hgx : g x
    · simp
    · exact absurd hgx (h x hfx)
    · simp
    · simp
  have hlt : (∑ x : α, if g x then 1 else 0) < ∑ x : α, if f x then 1 else 0 :=
    Finset.sum_lt_sum hle ⟨a, Finset.mem_univ a, by simp [hf, hg]⟩
  omega

/-- An alternating discrepancy cycle of length `L ≥ 2` between `X` and `Y`. -/
private structure AltCycle {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) Bool) (L : ℕ) where
  hL : 2 ≤ L
  row : Fin L → Fin m
  col : Fin L → Fin n
  htf : ∀ t : Fin L, X (row t) (col t) = true ∧ Y (row t) (col t) = false
  hft : ∀ t : Fin L,
    X (row ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) (col t) = false ∧
    Y (row ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) (col t) = true

private theorem exists_altCycle {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {X Y : FixedMarginSpace r c} (hXY : X ≠ Y) :
    ∃ L : ℕ, Nonempty (AltCycle X.1 Y.1 L) := by
  classical
  have hne : X.1 ≠ Y.1 := fun h ↦ hXY (Subtype.ext h)
  have hex_diff : ∃ i : Fin m, ∃ j : Fin n, X.1 i j ≠ Y.1 i j := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext fun i j ↦ h i j)
  obtain ⟨i₁, j₁, hij₁⟩ := hex_diff
  have hex0 : ∃ p : Fin m × Fin n, X.1 p.1 p.2 = true ∧ Y.1 p.1 p.2 = false := by
    cases hX : X.1 i₁ j₁ <;> cases hY : Y.1 i₁ j₁
    · exact absurd (hX.trans hY.symm) hij₁
    · have hrow : (∑ j : Fin n, if Y.1 i₁ j then 1 else 0) =
          ∑ j : Fin n, if X.1 i₁ j then 1 else 0 := by
        simpa [rowSum_apply] using (X.2.1 i₁).trans (Y.2.1 i₁).symm |>.symm
      obtain ⟨j₀, hY0, hX0⟩ := exists_false_true_of_sum_eq hrow hY hX
      exact ⟨(i₁, j₀), hX0, hY0⟩
    · exact ⟨(i₁, j₁), hX, hY⟩
    · exact absurd (hX.trans hY.symm) hij₁
  let Good := {p : Fin m × Fin n // X.1 p.1 p.2 = true ∧ Y.1 p.1 p.2 = false}
  have hstep_ex : ∀ p : Good,
      ∃ q : Good, X.1 q.1.1 p.1.2 = false ∧ Y.1 q.1.1 p.1.2 = true := by
    intro ⟨⟨i, j⟩, hX, hY⟩
    have hcol : (∑ i' : Fin m, if X.1 i' j then 1 else 0) =
        ∑ i' : Fin m, if Y.1 i' j then 1 else 0 := by
      simpa [colSum_apply] using (X.2.2 j).trans (Y.2.2 j).symm
    obtain ⟨i', hXi', hYi'⟩ := exists_false_true_of_sum_eq hcol hX hY
    have hrow : (∑ j' : Fin n, if Y.1 i' j' then 1 else 0) =
        ∑ j' : Fin n, if X.1 i' j' then 1 else 0 := by
      simpa [rowSum_apply] using (Y.2.1 i').trans (X.2.1 i').symm
    obtain ⟨j', hYj', hXj'⟩ := exists_false_true_of_sum_eq hrow hYi' hXi'
    exact ⟨⟨(i', j'), hXj', hYj'⟩, hXi', hYi'⟩
  let step : Good → Good := fun p ↦ (hstep_ex p).choose
  let seq : ℕ → Good := fun k ↦ step^[k] ⟨hex0.choose, hex0.choose_spec⟩
  have hseq_succ : ∀ k : ℕ,
      X.1 (seq (k + 1)).1.1 (seq k).1.2 = false ∧ Y.1 (seq (k + 1)).1.1 (seq k).1.2 = true := by
    intro k
    simpa [seq, step, Function.iterate_succ_apply'] using (hstep_ex (seq k)).choose_spec
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)) := by simp
  obtain ⟨a, b, hab, hrow_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (m + 1) ↦ (seq k.1).1.1) hcard
  have hex_ordered : ∃ u v : ℕ, u < v ∧ (seq u).1.1 = (seq v).1.1 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a.1, b.1, hlt, hrow_eq⟩
    · exact ⟨b.1, a.1, hgt, hrow_eq.symm⟩
  obtain ⟨u, v, huv, huv_eq⟩ := hex_ordered
  have hL : 2 ≤ v - u := by
    by_contra hlt
    have hv : v = u + 1 := by omega
    rw [hv] at huv_eq
    have h1 := (seq u).2.1
    have h2 := (hseq_succ u).1
    rw [← huv_eq, h1] at h2
    exact Bool.noConfusion h2
  refine ⟨v - u, ⟨{
    hL := hL
    row := fun t ↦ (seq (u + t.1)).1.1
    col := fun t ↦ (seq (u + t.1)).1.2
    htf := fun t ↦ (seq (u + t.1)).2
    hft := fun t ↦ ?_
  }⟩⟩
  by_cases hlt : t.1 + 1 < v - u
  · have hmod : (t.1 + 1) % (v - u) = t.1 + 1 := Nat.mod_eq_of_lt hlt
    simpa [hmod, Nat.add_assoc] using hseq_succ (u + t.1)
  · have ht_eq : t.1 + 1 = v - u := by omega
    have hmod : (t.1 + 1) % (v - u) = 0 := by rw [ht_eq, Nat.mod_self]
    have huv_add : u + t.1 + 1 = v := by omega
    have hsucc := hseq_succ (u + t.1)
    rw [huv_add, ← huv_eq] at hsucc
    simpa [hmod] using hsucc

private theorem hammingDist_swapBlockMatrix_lt {m n : ℕ}
    (X Y : Matrix (Fin m) (Fin n) Bool) {r0 r1 : Fin m} {c0 c1 : Fin n}
    (hsw : IsSwitchable X r0 r1 c0 c1)
    (h1 : X r0 c0 ≠ Y r0 c0) (h2 : X r1 c0 ≠ Y r1 c0) (h3 : X r1 c1 ≠ Y r1 c1) :
    hammingDist (swapBlockMatrix X r0 r1 c0 c1) Y + 2 ≤ hammingDist X Y := by
  rcases (isSwitchable_iff X r0 r1 c0 c1).mp hsw with ⟨hr, hc, _⟩
  let d : Matrix (Fin m) (Fin n) Bool → Fin m → Fin n → ℕ :=
    fun A i j ↦ if A i j ≠ Y i j then 1 else 0
  have hsplit : ∀ A : Matrix (Fin m) (Fin n) Bool,
      hammingDist A Y =
        (d A r0 c0 + d A r0 c1 + d A r1 c0 + d A r1 c1) +
        (∑ j ∈ (Finset.univ.erase c0).erase c1, (d A r0 j + d A r1 j)) +
        (∑ i ∈ (Finset.univ.erase r0).erase r1, ∑ j : Fin n, d A i j) := by
    intro A
    unfold hammingDist
    have hr1_mem : r1 ∈ (Finset.univ : Finset (Fin m)).erase r0 :=
      Finset.mem_erase.mpr ⟨hr.symm, Finset.mem_univ r1⟩
    have hc1_mem : c1 ∈ (Finset.univ : Finset (Fin n)).erase c0 :=
      Finset.mem_erase.mpr ⟨hc.symm, Finset.mem_univ c1⟩
    have hrow : ∀ i : Fin m, ∑ j : Fin n, d A i j =
        d A i c0 + d A i c1 + ∑ j ∈ (Finset.univ.erase c0).erase c1, d A i j := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0), ← Finset.add_sum_erase _ _ hc1_mem]
      omega
    change ∑ i : Fin m, ∑ j : Fin n, d A i j = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0), ← Finset.add_sum_erase _ _ hr1_mem,
      hrow r0, hrow r1, Finset.sum_add_distrib]
    omega
  let X' := swapBlockMatrix X r0 r1 c0 c1
  have hrest_col :
      ∑ j ∈ (Finset.univ.erase c0).erase c1, (d X' r0 j + d X' r1 j) =
        ∑ j ∈ (Finset.univ.erase c0).erase c1, (d X r0 j + d X r1 j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hnot : j ∉ ({c0, c1} : Finset (Fin n)) := by
      simp [(Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
    simp only [d, X', swapBlockMatrix_eq_of_not_mem X r0 r1 c0 c1 (Or.inr hnot)]
  have hrest_row :
      ∑ i ∈ (Finset.univ.erase r0).erase r1, ∑ j : Fin n, d X' i j =
        ∑ i ∈ (Finset.univ.erase r0).erase r1, ∑ j : Fin n, d X i j := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : i ∉ ({r0, r1} : Finset (Fin m)) := by
      simp [(Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]
    simp only [d, X', swapBlockMatrix_eq_of_not_mem X r0 r1 c0 c1 (Or.inl hnot)]
  have hflip : ∀ i j, (i = r0 ∨ i = r1) → (j = c0 ∨ j = c1) → X' i j = !X i j :=
    fun i j hi hj ↦ by simp [X', swapBlockMatrix_apply, hsw, hi, hj]
  have hbf : ∀ a b : Bool, a ≠ b → (!a) = b := by decide
  have hd1' : d X' r0 c0 = 0 := by simp [d, hflip r0 c0 (Or.inl rfl) (Or.inl rfl), hbf _ _ h1]
  have hd2' : d X' r1 c0 = 0 := by simp [d, hflip r1 c0 (Or.inr rfl) (Or.inl rfl), hbf _ _ h2]
  have hd3' : d X' r1 c1 = 0 := by simp [d, hflip r1 c1 (Or.inr rfl) (Or.inr rfl), hbf _ _ h3]
  have hd4' : d X' r0 c1 ≤ 1 := by dsimp only [d]; split_ifs <;> omega
  rw [hsplit X', hsplit X, hrest_col, hrest_row, hd1', hd2', hd3',
    show d X r0 c0 = 1 by simp [d, h1], show d X r1 c0 = 1 by simp [d, h2],
    show d X r1 c1 = 1 by simp [d, h3]]
  omega

private theorem exists_swap_reducing_of_altCycle {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {X Y : FixedMarginSpace r c} :
    ∀ {L : ℕ}, AltCycle X.1 Y.1 L →
      (∃ θ φ, hammingDist (swapMove θ φ X).1 Y.1 < hammingDist X.1 Y.1) ∨
      (∃ θ φ, hammingDist X.1 (swapMove θ φ Y).1 < hammingDist X.1 Y.1) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro C
    have hL : 2 ≤ L := C.hL
    let t0 : Fin L := ⟨0, by omega⟩; let t1 : Fin L := ⟨1, by omega⟩
    let r0 := C.row t0; let r1 := C.row t1; let c0 := C.col t0; let c1 := C.col t1
    have h00 : X.1 r0 c0 = true ∧ Y.1 r0 c0 = false := C.htf t0
    have h10 : X.1 r1 c0 = false ∧ Y.1 r1 c0 = true := by
      simpa [r1, c0, t0, t1, Nat.mod_eq_of_lt (by omega : 1 < L)] using C.hft t0
    have h11 : X.1 r1 c1 = true ∧ Y.1 r1 c1 = false := C.htf t1
    have hr : r0 ≠ r1 := fun h ↦ by rw [h] at h00; exact Bool.noConfusion (h00.1.symm.trans h10.1)
    have hc : c0 ≠ c1 := fun h ↦ by rw [h] at h10; exact Bool.noConfusion (h10.1.symm.trans h11.1)
    cases hX01 : X.1 r0 c1
    · left
      refine ⟨mkIndexPair hr, mkIndexPair hc, ?_⟩
      have hsw : IsSwitchable X.1 r0 r1 c0 c1 :=
        (isSwitchable_iff _ _ _ _ _).mpr ⟨hr, hc, Or.inl ⟨h00.1, hX01, h10.1, h11.1⟩⟩
      have hlt := hammingDist_swapBlockMatrix_lt X.1 Y.1 hsw
        (by rw [h00.1, h00.2]; decide) (by rw [h10.1, h10.2]; decide)
        (by rw [h11.1, h11.2]; decide)
      rw [swapMove_val, swapOnPairs_mkIndexPair]; omega
    · cases hY01 : Y.1 r0 c1
      · have hL3 : 3 ≤ L := by
          by_contra hlt
          have hL2 : L = 2 := by omega
          have hcontra := (C.hft t1).1
          have hidx : (⟨(1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = t0 :=
            Fin.ext (by dsimp [t0]; rw [hL2])
          rw [hidx] at hcontra
          exact Bool.noConfusion (hX01.symm.trans hcontra)
        refine ih (L - 1) (by omega) {
          hL := by omega
          row := fun t ↦ if t.1 = 0 then C.row ⟨0, by omega⟩ else C.row ⟨t.1 + 1, by omega⟩
          col := fun t ↦ C.col ⟨t.1 + 1, by omega⟩
          htf := fun t ↦ by
            by_cases ht : t.1 = 0
            · simpa [ht] using And.intro hX01 hY01
            · simpa [ht] using C.htf ⟨t.1 + 1, by omega⟩
          hft := fun t ↦ by
            by_cases hlast : t.1 + 1 < L - 1
            · have hmod1 : (t.1 + 1) % (L - 1) = t.1 + 1 := Nat.mod_eq_of_lt hlast
              have hne0 : (t.1 + 1) % (L - 1) ≠ 0 := by omega
              have hmod2 : (t.1 + 1 + 1) % L = t.1 + 1 + 1 := Nat.mod_eq_of_lt (by omega)
              have heq : (⟨(t.1 + 1) % (L - 1) + 1, by omega⟩ : Fin L) =
                  ⟨(t.1 + 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [hmod1, hmod2])
              simpa [hne0, heq] using C.hft ⟨t.1 + 1, by omega⟩
            · have hmod1 : (t.1 + 1) % (L - 1) = 0 := by
                rw [show t.1 + 1 = L - 1 by omega, Nat.mod_self]
              have hmod2 : (t.1 + 1 + 1) % L = 0 := by
                rw [show t.1 + 1 + 1 = L by omega, Nat.mod_self]
              have heq : (⟨0, by omega⟩ : Fin L) =
                  ⟨(t.1 + 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [hmod2])
              simpa [hmod1, heq] using C.hft ⟨t.1 + 1, by omega⟩ }
      · right
        refine ⟨mkIndexPair hr, mkIndexPair hc, ?_⟩
        have hsw : IsSwitchable Y.1 r0 r1 c0 c1 :=
          (isSwitchable_iff _ _ _ _ _).mpr ⟨hr, hc, Or.inr ⟨h00.2, hY01, h10.2, h11.2⟩⟩
        have hlt := hammingDist_swapBlockMatrix_lt Y.1 X.1 hsw
          (by rw [h00.1, h00.2]; decide) (by rw [h10.1, h10.2]; decide)
          (by rw [h11.1, h11.2]; decide)
        rw [swapMove_val, swapOnPairs_mkIndexPair, hammingDist_comm X.1, hammingDist_comm X.1 Y.1]
        omega

/-- Ryser's connectivity theorem: any two binary matrices with the same row and column sums are
connected by a finite sequence of `2 × 2` checkerboard swap moves. -/
theorem swapReachable_all {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    (X Y : FixedMarginSpace r c) : SwapReachable X Y := by
  suffices h : ∀ d : ℕ, ∀ X Y : FixedMarginSpace r c,
      hammingDist X.1 Y.1 = d → SwapReachable X Y from
    h (hammingDist X.1 Y.1) X Y rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro X Y hd
    by_cases hXY : X = Y
    · subst hXY
      exact SwapReachable.refl X
    · obtain ⟨L, ⟨C⟩⟩ := exists_altCycle hXY
      rcases exists_swap_reducing_of_altCycle C with ⟨θ, φ, hlt⟩ | ⟨θ, φ, hlt⟩
      · exact SwapReachable.step θ φ rfl
          (ih _ (hd ▸ hlt) (swapMove θ φ X) Y rfl)
      · have hreach : SwapReachable X (swapMove θ φ Y) :=
          ih _ (hd ▸ hlt) X (swapMove θ φ Y) rfl
        exact hreach.trans (SwapReachable.single θ φ (swapMove_involutive θ φ Y))

/-! ## Irreducibility, Aperiodicity, and Primitivity of the Chains -/

private theorem pow_pos_of_nonneg_of_pow_pos_mul {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : ∀ x y, 0 ≤ A x y) {a b : ℕ} {x y z : S}
    (ha : 0 < (A ^ a) x y) (hb : 0 < (A ^ b) y z) :
    0 < (A ^ (a + b)) x z := by
  have hpow_nonneg : ∀ k : ℕ, ∀ u v : S, 0 ≤ (A ^ k) u v := by
    intro k
    induction k with
    | zero =>
      intro u v
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro u v
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih u w) (hA w v)
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun w _ ↦ mul_nonneg (hpow_nonneg a x w) (hpow_nonneg b w z))
    ⟨y, Finset.mem_univ y, mul_pos ha hb⟩

private theorem nonLazySwapMatrix_pos_of_swapMove {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (θ : IndexPair m) (φ : IndexPair n)
    {X Y : FixedMarginSpace r c} (h : swapMove θ φ X = Y) :
    0 < nonLazySwapMatrix r c X Y := by
  rw [nonLazySwapMatrix_apply]
  have hmpos : (0 : ℝ) < (m.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hnpos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  refine mul_pos (inv_pos.mpr (mul_pos hmpos hnpos)) ?_
  refine Finset.sum_pos'
    (fun θ' _ ↦ Finset.sum_nonneg fun φ' _ ↦ by split_ifs <;> norm_num) ?_
  refine ⟨θ, Finset.mem_univ θ, ?_⟩
  refine Finset.sum_pos' (fun φ' _ ↦ by split_ifs <;> norm_num) ?_
  exact ⟨φ, Finset.mem_univ φ, by simp [h]⟩

private theorem exists_pow_pos_of_swapReachable {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ}
    {A : Matrix (FixedMarginSpace r c) (FixedMarginSpace r c) ℝ}
    (hA : ∀ X Y, 0 ≤ A X Y)
    (hstep : ∀ (θ : IndexPair m) (φ : IndexPair n) (X Y : FixedMarginSpace r c),
      swapMove θ φ X = Y → 0 < A X Y)
    {X Y : FixedMarginSpace r c} (hreach : SwapReachable X Y) :
    ∃ k : ℕ, 0 < (A ^ k) X Y := by
  induction hreach with
  | refl X => exact ⟨0, by simp⟩
  | @step X' Y' _ θ φ h _ ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : 0 < (A ^ 1) X' Y' := by simpa using hstep θ φ X' Y' h
    exact ⟨1 + k, pow_pos_of_nonneg_of_pow_pos_mul hA h1 hk⟩

/-- The non-lazy swap chain is irreducible on every fixed-margin space when
`2 ≤ m` and `2 ≤ n`. -/
theorem isIrreducible_nonLazySwapMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (nonLazySwapMatrix r c).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (nonLazySwapMatrix_nonneg r c)]
  intro X Y
  obtain ⟨k, hk⟩ := exists_pow_pos_of_swapReachable (nonLazySwapMatrix_nonneg r c)
    (fun θ φ _ _ h ↦ nonLazySwapMatrix_pos_of_swapMove r c hm hn θ φ h)
    (swapReachable_all X Y)
  obtain ⟨θ⟩ := Fintype.card_pos_iff.mp (card_indexPair_pos hm)
  obtain ⟨φ⟩ := Fintype.card_pos_iff.mp (card_indexPair_pos hn)
  have h1 : 0 < ((nonLazySwapMatrix r c) ^ 1) X (swapMove θ φ X) := by
    simpa using nonLazySwapMatrix_pos_of_swapMove r c hm hn θ φ rfl
  have h2 : 0 < ((nonLazySwapMatrix r c) ^ 1) (swapMove θ φ X) X := by
    simpa using nonLazySwapMatrix_pos_of_swapMove r c hm hn θ φ (swapMove_involutive θ φ X)
  have hloop : 0 < ((nonLazySwapMatrix r c) ^ 2) X X :=
    pow_pos_of_nonneg_of_pow_pos_mul (nonLazySwapMatrix_nonneg r c) h1 h2
  exact ⟨2 + k, by omega,
    pow_pos_of_nonneg_of_pow_pos_mul (nonLazySwapMatrix_nonneg r c) hloop hk⟩

/-- The lazy swap chain is primitive on every fixed-margin space when `2 ≤ m`
and `2 ≤ n`. -/
theorem isPrimitive_lazySwapMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (lazySwapMatrix r c).IsPrimitive := by
  rw [lazySwapMatrix_def]
  exact Matrix.isPrimitive_lazyChain_of_isIrreducible
    (isIrreducible_nonLazySwapMatrix r c hm hn)

/-- The lazy swap chain is irreducible on every fixed-margin space when `2 ≤ m`
and `2 ≤ n`. -/
theorem isIrreducible_lazySwapMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (lazySwapMatrix r c).IsIrreducible :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_lazySwapMatrix r c hm hn)).1

/-- The lazy swap chain is aperiodic on every fixed-margin space when `2 ≤ m`
and `2 ≤ n`. -/
theorem isAperiodic_lazySwapMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (lazySwapMatrix r c).IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_lazySwapMatrix r c hm hn)).2

/-- The two-row heat-bath chain is irreducible on every nonempty fixed-margin space when
`2 ≤ m`. -/
theorem isIrreducible_heatBathMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) [Nonempty (FixedMarginSpace r c)] :
    (heatBathMatrix r c).IsIrreducible := by
  have hnonneg : ∀ X Y : FixedMarginSpace r c, 0 ≤ heatBathMatrix r c X Y :=
    ((isStochasticMatrix_iff _).mp (isStochasticMatrix_heatBathMatrix r c hm)).1
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnonneg]
  intro X Y
  obtain ⟨k, hk⟩ := exists_pow_pos_of_swapReachable hnonneg
    (fun θ φ _ _ h ↦ heatBathMatrix_pos_of_swapMove r c hm θ φ h)
    (swapReachable_all X Y)
  have hdiag : 0 < ((heatBathMatrix r c) ^ 1) X X := by
    simpa using heatBathMatrix_diag_pos r c hm X
  exact ⟨1 + k, by omega, pow_pos_of_nonneg_of_pow_pos_mul hnonneg hdiag hk⟩

/-- The two-row heat-bath chain is aperiodic on every nonempty fixed-margin space when
`2 ≤ m`. -/
theorem isAperiodic_heatBathMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) [Nonempty (FixedMarginSpace r c)] :
    (heatBathMatrix r c).IsAperiodic := by
  have hnonneg : ∀ X Y : FixedMarginSpace r c, 0 ≤ heatBathMatrix r c X Y :=
    ((isStochasticMatrix_iff _).mp (isStochasticMatrix_heatBathMatrix r c hm)).1
  rw [Matrix.isAperiodic_iff]
  intro X
  refine ⟨1, fun k hk ↦ ?_⟩
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simpa using heatBathMatrix_diag_pos r c hm X
    · have hk1 : 1 ≤ k := by omega
      have h1 : 0 < ((heatBathMatrix r c) ^ 1) X X := by
        simpa using heatBathMatrix_diag_pos r c hm X
      simpa [Nat.add_comm] using pow_pos_of_nonneg_of_pow_pos_mul hnonneg (ih hk1) h1

/-- The two-row heat-bath chain is primitive on every nonempty fixed-margin space when
`2 ≤ m`. -/
theorem isPrimitive_heatBathMatrix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hm : 2 ≤ m) [Nonempty (FixedMarginSpace r c)] :
    (heatBathMatrix r c).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr
    ⟨isIrreducible_heatBathMatrix r c hm, isAperiodic_heatBathMatrix r c hm⟩

/-! ## Sharpness Example for the Spectral Gap Bound -/

/-- Row margin vector with first two entries equal to `1` and all remaining entries `0`. -/
def sharpRowMargin (m : ℕ) : Fin m → ℕ :=
  fun i ↦ if i.1 < 2 then 1 else 0

/-- Definitional equation for `sharpRowMargin`. -/
theorem sharpRowMargin_def (m : ℕ) :
    sharpRowMargin m = fun i ↦ if i.1 < 2 then 1 else 0 := by rfl

/-- Entrywise evaluation of `sharpRowMargin`. -/
@[simp]
theorem sharpRowMargin_apply (m : ℕ) (i : Fin m) :
    sharpRowMargin m i = if i.1 < 2 then 1 else 0 := by rfl

/-- Column margin vector with first two entries equal to `1` and all remaining entries `0`. -/
def sharpColMargin (n : ℕ) : Fin n → ℕ :=
  fun j ↦ if j.1 < 2 then 1 else 0

/-- Definitional equation for `sharpColMargin`. -/
theorem sharpColMargin_def (n : ℕ) :
    sharpColMargin n = fun j ↦ if j.1 < 2 then 1 else 0 := by rfl

/-- Entrywise evaluation of `sharpColMargin`. -/
@[simp]
theorem sharpColMargin_apply (n : ℕ) (j : Fin n) :
    sharpColMargin n j = if j.1 < 2 then 1 else 0 := by rfl

private def sharpMatrix0 (m n : ℕ) : Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j ↦ decide ((i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1))

private def sharpMatrix1 (m n : ℕ) : Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j ↦ decide ((i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0))

private theorem sum_sharp_indicator {k : ℕ} (a b : ℕ) (ha : a < k) (hb : b < k) (idx : ℕ) :
    (∑ x : Fin k, if decide ((idx = 0 ∧ x.1 = a) ∨ (idx = 1 ∧ x.1 = b)) then 1 else 0) =
      if idx < 2 then 1 else 0 := by
  by_cases h0 : idx = 0
  · have hsum :
        (∑ x : Fin k, if decide ((idx = 0 ∧ x.1 = a) ∨ (idx = 1 ∧ x.1 = b)) then 1 else 0) =
          ∑ x : Fin k, if x = (⟨a, ha⟩ : Fin k) then 1 else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by simp [h0, Fin.ext_iff]
    rw [hsum, Finset.sum_ite_eq']
    simp [h0]
  · by_cases h1 : idx = 1
    · have hsum :
          (∑ x : Fin k, if decide ((idx = 0 ∧ x.1 = a) ∨ (idx = 1 ∧ x.1 = b)) then 1 else 0) =
            ∑ x : Fin k, if x = (⟨b, hb⟩ : Fin k) then 1 else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by simp [h1, Fin.ext_iff]
      rw [hsum, Finset.sum_ite_eq']
      simp [h1]
    · simp [h0, h1, show ¬ idx < 2 by omega]

private theorem rowSum_sharpMatrix0 {m n : ℕ} (hn : 2 ≤ n) (i : Fin m) :
    rowSum (sharpMatrix0 m n) i = sharpRowMargin m i := by
  simpa [rowSum_apply, sharpMatrix0, sharpRowMargin_apply] using
    sum_sharp_indicator 0 1 (by omega : 0 < n) (by omega : 1 < n) i.1

private theorem colSum_sharpMatrix0 {m n : ℕ} (hm : 2 ≤ m) (j : Fin n) :
    colSum (sharpMatrix0 m n) j = sharpColMargin n j := by
  rw [colSum_apply, sharpColMargin_apply,
    ← sum_sharp_indicator 0 1 (by omega : 0 < m) (by omega : 1 < m) j.1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sharpMatrix0, Matrix.of_apply, and_comm]

private theorem rowSum_sharpMatrix1 {m n : ℕ} (hn : 2 ≤ n) (i : Fin m) :
    rowSum (sharpMatrix1 m n) i = sharpRowMargin m i := by
  simpa [rowSum_apply, sharpMatrix1, sharpRowMargin_apply] using
    sum_sharp_indicator 1 0 (by omega : 1 < n) (by omega : 0 < n) i.1

private theorem colSum_sharpMatrix1 {m n : ℕ} (hm : 2 ≤ m) (j : Fin n) :
    colSum (sharpMatrix1 m n) j = sharpColMargin n j := by
  rw [colSum_apply, sharpColMargin_apply,
    ← sum_sharp_indicator 1 0 (by omega : 1 < m) (by omega : 0 < m) j.1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sharpMatrix1, Matrix.of_apply]
  have hiff : ((i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)) ↔
      ((j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 1 ∧ i.1 = 0)) := by tauto
  simp only [decide_eq_true_eq, hiff]

/-- The first sharpness witness matrix, with `1`s at `(0, 0)` and `(1, 1)` and `0`s elsewhere. -/
def sharpMat0 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    FixedMarginSpace (sharpRowMargin m) (sharpColMargin n) :=
  ⟨sharpMatrix0 m n, rowSum_sharpMatrix0 hn, colSum_sharpMatrix0 hm⟩

/-- Entrywise evaluation of `sharpMat0`. -/
@[simp]
theorem sharpMat0_val_apply {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (i : Fin m) (j : Fin n) :
    (sharpMat0 hm hn).1 i j = decide ((i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1)) := by rfl

/-- The second sharpness witness matrix, with `1`s at `(0, 1)` and `(1, 0)` and `0`s elsewhere. -/
def sharpMat1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    FixedMarginSpace (sharpRowMargin m) (sharpColMargin n) :=
  ⟨sharpMatrix1 m n, rowSum_sharpMatrix1 hn, colSum_sharpMatrix1 hm⟩

/-- Entrywise evaluation of `sharpMat1`. -/
@[simp]
theorem sharpMat1_val_apply {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (i : Fin m) (j : Fin n) :
    (sharpMat1 hm hn).1 i j = decide ((i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)) := by rfl

/-- The two sharpness witness matrices are distinct. -/
theorem sharpMat0_ne_sharpMat1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    sharpMat0 hm hn ≠ sharpMat1 hm hn := by
  intro h
  have h00 := congrArg (fun X ↦ X.1 ⟨0, by omega⟩ ⟨0, by omega⟩) h
  simp at h00

private theorem sum_pair_eq_of_zero_outside {k : ℕ} (hk : 2 ≤ k) (f : Fin k → Bool)
    (hzero : ∀ x : Fin k, 2 ≤ x.1 → f x = false) :
    (∑ x : Fin k, if f x then 1 else 0) =
      (if f ⟨0, by omega⟩ then 1 else 0) + (if f ⟨1, by omega⟩ then 1 else 0) := by
  let x0 : Fin k := ⟨0, by omega⟩
  let x1 : Fin k := ⟨1, by omega⟩
  have hx01 : x0 ≠ x1 := by simp [x0, x1, Fin.ext_iff]
  have hx1_mem : x1 ∈ (Finset.univ : Finset (Fin k)).erase x0 :=
    Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_univ x1⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0),
    ← Finset.add_sum_erase _ _ hx1_mem]
  have hrest : ∑ x ∈ (Finset.univ.erase x0).erase x1, (if f x then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have h1 : x ≠ x1 := (Finset.mem_erase.mp hx).1
    have h0 : x ≠ x0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hge2 : 2 ≤ x.1 := by
      have hx0 : x.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have hx1 : x.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
      omega
    simp [hzero x hge2]
  rw [hrest, add_zero]

/-- Every binary matrix with margins `(sharpRowMargin m, sharpColMargin n)` is either
`sharpMat0` or `sharpMat1`. -/
theorem eq_sharpMat0_or_sharpMat1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (X : FixedMarginSpace (sharpRowMargin m) (sharpColMargin n)) :
    X = sharpMat0 hm hn ∨ X = sharpMat1 hm hn := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  have hrow_zero : ∀ i : Fin m, 2 ≤ i.1 → ∀ j : Fin n, X.1 i j = false := by
    intro i hi j
    have hsum : rowSum X.1 i = 0 := by
      rw [X.2.1 i, sharpRowMargin_apply]; simp [show ¬ i.1 < 2 by omega]
    rw [rowSum_apply, Finset.sum_eq_zero_iff] at hsum
    have hj := hsum j (Finset.mem_univ j)
    cases hX : X.1 i j <;> simp [hX] at hj ⊢
  have hcol_zero : ∀ j : Fin n, 2 ≤ j.1 → ∀ i : Fin m, X.1 i j = false := by
    intro j hj i
    have hsum : colSum X.1 j = 0 := by
      rw [X.2.2 j, sharpColMargin_apply]; simp [show ¬ j.1 < 2 by omega]
    rw [colSum_apply, Finset.sum_eq_zero_iff] at hsum
    have hi := hsum i (Finset.mem_univ i)
    cases hX : X.1 i j <;> simp [hX] at hi ⊢
  have hr0 : (if X.1 i0 j0 then 1 else 0) + (if X.1 i0 j1 then 1 else 0) = 1 := by
    have h := sum_pair_eq_of_zero_outside hn (fun j ↦ X.1 i0 j) (fun j hj ↦ hcol_zero j hj i0)
    have hsum : rowSum X.1 i0 = 1 := by rw [X.2.1 i0, sharpRowMargin_apply]; simp [i0]
    rw [rowSum_apply] at hsum; exact h.symm.trans hsum
  have hr1 : (if X.1 i1 j0 then 1 else 0) + (if X.1 i1 j1 then 1 else 0) = 1 := by
    have h := sum_pair_eq_of_zero_outside hn (fun j ↦ X.1 i1 j) (fun j hj ↦ hcol_zero j hj i1)
    have hsum : rowSum X.1 i1 = 1 := by rw [X.2.1 i1, sharpRowMargin_apply]; simp [i1]
    rw [rowSum_apply] at hsum; exact h.symm.trans hsum
  have hc0 : (if X.1 i0 j0 then 1 else 0) + (if X.1 i1 j0 then 1 else 0) = 1 := by
    have h := sum_pair_eq_of_zero_outside hm (fun i ↦ X.1 i j0) (fun i hi ↦ hrow_zero i hi j0)
    have hsum : colSum X.1 j0 = 1 := by rw [X.2.2 j0, sharpColMargin_apply]; simp [j0]
    rw [colSum_apply] at hsum; exact h.symm.trans hsum
  have hfin_lt2 : ∀ {k : ℕ} (hk : 2 ≤ k) (x : Fin k), x.1 < 2 →
      x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ := by
    intro k hk x hx
    by_cases h0 : x.1 = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by dsimp; omega))
  have heq_of_2x2 : ∀ (Y : FixedMarginSpace (sharpRowMargin m) (sharpColMargin n)),
      (∀ i : Fin m, 2 ≤ i.1 → ∀ j : Fin n, Y.1 i j = false) →
      (∀ j : Fin n, 2 ≤ j.1 → ∀ i : Fin m, Y.1 i j = false) →
      X.1 i0 j0 = Y.1 i0 j0 → X.1 i0 j1 = Y.1 i0 j1 →
      X.1 i1 j0 = Y.1 i1 j0 → X.1 i1 j1 = Y.1 i1 j1 → X = Y := by
    intro Y hYr hYc h00 h01 h10 h11
    apply Subtype.ext; ext i j
    by_cases hi : 2 ≤ i.1
    · rw [hrow_zero i hi j, hYr i hi j]
    · by_cases hj : 2 ≤ j.1
      · rw [hcol_zero j hj i, hYc j hj i]
      · rcases hfin_lt2 hm i (by omega) with rfl | rfl <;>
          rcases hfin_lt2 hn j (by omega) with rfl | rfl <;> assumption
  cases h00 : X.1 i0 j0
  · right
    have h01 : X.1 i0 j1 = true := by cases h : X.1 i0 j1 <;> simp [h00, h] at hr0 ⊢
    have h10 : X.1 i1 j0 = true := by cases h : X.1 i1 j0 <;> simp [h00, h] at hc0 ⊢
    have h11 : X.1 i1 j1 = false := by cases h : X.1 i1 j1 <;> simp [h10, h] at hr1 ⊢
    exact heq_of_2x2 (sharpMat1 hm hn)
      (fun i hi j ↦ by simp [show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega])
      (fun j hj i ↦ by simp [show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega])
      (by simp [h00, i0, j0]) (by simp [h01, i0, j1])
      (by simp [h10, i1, j0]) (by simp [h11, i1, j1])
  · left
    have h01 : X.1 i0 j1 = false := by cases h : X.1 i0 j1 <;> simp [h00, h] at hr0 ⊢
    have h10 : X.1 i1 j0 = false := by cases h : X.1 i1 j0 <;> simp [h00, h] at hc0 ⊢
    have h11 : X.1 i1 j1 = true := by cases h : X.1 i1 j1 <;> simp [h10, h] at hr1 ⊢
    exact heq_of_2x2 (sharpMat0 hm hn)
      (fun i hi j ↦ by simp [show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega])
      (fun j hj i ↦ by simp [show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega])
      (by simp [h00, i0, j0]) (by simp [h01, i0, j1])
      (by simp [h10, i1, j0]) (by simp [h11, i1, j1])

/-- The sharpness fixed-margin space has cardinality `2` whenever `2 ≤ m` and `2 ≤ n`. -/
theorem card_fixedMarginSpace_sharp {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Fintype.card (FixedMarginSpace (sharpRowMargin m) (sharpColMargin n)) = 2 := by
  have huniv :
      (Finset.univ : Finset (FixedMarginSpace (sharpRowMargin m) (sharpColMargin n))) =
        {sharpMat0 hm hn, sharpMat1 hm hn} := by
    ext X
    simp [eq_sharpMat0_or_sharpMat1 hm hn X]
  rw [← Finset.card_univ, huniv, Finset.card_pair (sharpMat0_ne_sharpMat1 hm hn)]

/-- Off-diagonal transition probability of the lazy swap chain from `sharpMat0` to `sharpMat1`. -/
theorem lazySwapMatrix_sharp_offDiag {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    lazySwapMatrix (sharpRowMargin m) (sharpColMargin n) (sharpMat0 hm hn) (sharpMat1 hm hn) =
      (2 : ℝ)⁻¹ * ((m.choose 2 : ℝ)⁻¹ * (n.choose 2 : ℝ)⁻¹) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  let θ0 : IndexPair m := mkIndexPair hi01
  let φ0 : IndexPair n := mkIndexPair hj01
  have huniq : ∀ (θ : IndexPair m) (φ : IndexPair n),
      swapMove θ φ (sharpMat0 hm hn) = sharpMat1 hm hn ↔ θ = θ0 ∧ φ = φ0 := by
    intro θ φ
    constructor
    · intro h
      have hmem : ∀ (i : Fin m) (j : Fin n),
          (sharpMat0 hm hn).1 i j ≠ (sharpMat1 hm hn).1 i j → i ∈ θ.1 ∧ j ∈ φ.1 := by
        intro i j hne
        by_contra hnot
        have heq : (swapMove θ φ (sharpMat0 hm hn)).1 i j = (sharpMat0 hm hn).1 i j := by
          rw [swapMove_val]
          exact swapOnPairs_eq_of_not_mem (sharpMat0 hm hn).1 θ φ (not_and_or.mp hnot)
        rw [h] at heq
        exact hne heq.symm
      have h00 := hmem i0 j0 (by simp [i0, j0])
      have h11 := hmem i1 j1 (by simp [i1, j1])
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [mkIndexPair_val]
        have hsub : ({i0, i1} : Finset (Fin m)) ⊆ θ.1 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact h00.1; exact h11.1]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [θ.2, Finset.card_pair hi01])).symm
      · rw [mkIndexPair_val]
        have hsub : ({j0, j1} : Finset (Fin n)) ⊆ φ.1 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact h00.2; exact h11.2]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [φ.2, Finset.card_pair hj01])).symm
    · rintro ⟨rfl, rfl⟩
      have hsw : IsSwitchable (sharpMat0 hm hn).1 i0 i1 j0 j1 :=
        (isSwitchable_iff _ _ _ _ _).mpr ⟨hi01, hj01, Or.inl (by simp [i0, i1, j0, j1])⟩
      apply Subtype.ext; ext i j
      rw [swapMove_val, swapOnPairs_mkIndexPair, swapBlockMatrix_apply, sharpMat1_val_apply,
        sharpMat0_val_apply]
      by_cases hi : i = i0 ∨ i = i1
      · by_cases hj : j = j0 ∨ j = j1
        · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
            simp [hsw, i0, i1, j0, j1]
        · simp [hj, show j.1 ≠ 0 from fun h ↦ hj (Or.inl (Fin.ext h)),
            show j.1 ≠ 1 from fun h ↦ hj (Or.inr (Fin.ext h))]
      · simp [hi, show i.1 ≠ 0 from fun h ↦ hi (Or.inl (Fin.ext h)),
          show i.1 ≠ 1 from fun h ↦ hi (Or.inr (Fin.ext h))]
  have hsum :
      ∑ θ : IndexPair m, ∑ φ : IndexPair n,
          (if swapMove θ φ (sharpMat0 hm hn) = sharpMat1 hm hn then (1 : ℝ) else 0) = 1 := by
    have hcongr :
        ∑ θ : IndexPair m, ∑ φ : IndexPair n,
            (if swapMove θ φ (sharpMat0 hm hn) = sharpMat1 hm hn then (1 : ℝ) else 0) =
          ∑ θ : IndexPair m, ∑ φ : IndexPair n,
            if θ = θ0 ∧ φ = φ0 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun φ _ ↦ by simp [huniq θ φ]
    rw [hcongr]
    simp [ite_and]
  rw [lazySwapMatrix_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (sharpMat0_ne_sharpMat1 hm hn)), zero_add,
    nonLazySwapMatrix_apply, hsum, mul_one, mul_inv]
  ring

/-- Off-diagonal transition probability of the lazy swap chain from `sharpMat1` to `sharpMat0`. -/
theorem lazySwapMatrix_sharp_offDiag_symm {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    lazySwapMatrix (sharpRowMargin m) (sharpColMargin n) (sharpMat1 hm hn) (sharpMat0 hm hn) =
      (2 : ℝ)⁻¹ * ((m.choose 2 : ℝ)⁻¹ * (n.choose 2 : ℝ)⁻¹) := by
  have hsymm :
      lazySwapMatrix (sharpRowMargin m) (sharpColMargin n) (sharpMat1 hm hn) (sharpMat0 hm hn) =
        lazySwapMatrix (sharpRowMargin m) (sharpColMargin n)
          (sharpMat0 hm hn) (sharpMat1 hm hn) := by
    simp only [lazySwapMatrix_apply, nonLazySwapMatrix_symm, eq_comm]
  rw [hsymm, lazySwapMatrix_sharp_offDiag hm hn]

/-- Sharpness of the spectral gap bound: for the two-state margins `(sharpRowMargin m,
sharpColMargin n)` with `2 ≤ m` and `2 ≤ n`, the lazy swap chain has exact spectral gap
`((m.choose 2)⁻¹ * (n.choose 2)⁻¹)`. -/
theorem spectralGap_lazySwapMatrix_sharp {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (lazySwapMatrix (sharpRowMargin m) (sharpColMargin n)).spectralGap =
      (m.choose 2 : ℝ)⁻¹ * (n.choose 2 : ℝ)⁻¹ := by
  rw [Matrix.spectralGap_two_state
    (isStochasticMatrix_lazySwapMatrix (sharpRowMargin m) (sharpColMargin n) hm hn)
    (card_fixedMarginSpace_sharp hm hn)
    (sharpMat0_ne_sharpMat1 hm hn),
    lazySwapMatrix_sharp_offDiag hm hn,
    lazySwapMatrix_sharp_offDiag_symm hm hn]
  ring

end Papers.arxiv_2606_22636
