module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.MainOracles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Sparse Smith Normal Form Algorithm Modulo `p^2` and Main Complexity Theorem (Theorem 7.3)

This module assembles Algorithm A1–A9 (`main.tex:1120-1177`) in the working Galois-ring query
monad `GaloisRingBBQuery p f n` and compiles it to the base-ring query monad `BaseRingBBQuery p n`
via `compileGaloisRingToBase`, proving **Theorem 7.3 (`thm:main-complexity`,
`main.tex:1350-1373`)**:

- `SnfAlgRand`: uniform finite randomness space for Algorithm A1–A9.
- `snfModP2M`: full Monte Carlo sparse SNF algorithm A1–A9 over `GR(p^2, d)`.
- `snfModP2M_failProb_le` and `cost_snfModP2M_le`: exact failure-probability bound
  `snfFailNum n / |F|` and pointwise worst-case working-ring cost bound `mainSnfWorkingCost`.
- `main_snf_complexity`: **Theorem 7.3 (`thm:main-complexity`)**, establishing error probability
  `≤ ε`, working-ring expected cost `softO(n^{3 - 1/(ω - 1)})` over `GR(p^2, d)`, and base-ring
  expected cost `O(d^3 log p) * softO(n^{3 - 1/(ω - 1)})` over `ℤ/p²ℤ` with
  `d = O(log n + log(1/ε))`.
- `main_snf_complexity_cubic`: unconditional `ω = 3` (`softO(n^{5/2})`) instantiation using
  classical schoolbook multiplication (`hasUniformMatMulBound_three`).
- `nondegenerate_witness_snf_3x3`: concrete intended-domain non-vacuity witness on a `3 × 3`
  matrix over `ℤ/9ℤ` with Smith multiplicities `(1, 1, 1)`.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix Polynomial BigOperators

/-! ### Randomness space and full Algorithm A1–A9 (`snfModP2M`) -/

/-- Uniform finite randomness space for Algorithm A1–A9 on `n × n` matrices over `GR(p^2, d)` with
matrix-multiplication exponent `ω`. -/
@[ext] structure SnfAlgRand (ω : ℝ) (n : ℕ) (F : Type) where
  /-- Randomness for Step A2 (ranking `A₀ = A mod p`). -/
  rA0 : Fin (Nat.log 2 n + 1) → Fin 1 → RankSingleTrialRand n 1 F
  /-- Randomness for Step A4 (ranking `A / p mod p` when `a = 0`). -/
  rA1 : Fin (Nat.log 2 n + 1) → Fin 1 → RankSingleTrialRand n 1 F
  /-- Global Beneš rank-profile preconditioner parameters `(P₀, Q₀)` for Step A5. -/
  θ_glob : BenesPair n F
  /-- Per-rank EGGSV solver randomness for `B₀` (`1 ≤ a < n`, `t = chosenBlockSize ω n a k`). -/
  slotB0 : (idx : Fin (n - 1)) →
    EggsvSolveRand
      (paddedBlockCount (idx.1 + 1) (chosenBlockSize ω n (idx.1 + 1) (n - (idx.1 + 1))))
      (chosenBlockSize ω n (idx.1 + 1) (n - (idx.1 + 1))) F
  /-- Per-rank Wiedemann binary search randomness for `T` (`1 ≤ a < n`). -/
  slotT : (idx : Fin (n - 1)) →
    Fin (Nat.log 2 (n - (idx.1 + 1)) + 1) → Fin 1 →
      RankSingleTrialRand (n - (idx.1 + 1))
        (chosenBlockSize ω n (idx.1 + 1) (n - (idx.1 + 1))) F

/-- Product equivalence unpacking `SnfAlgRand` into its independent coordinate spaces. -/
noncomputable def snfAlgRandEquiv (ω : ℝ) (n : ℕ) (F : Type) :
    SnfAlgRand ω n F ≃
      ((Fin (Nat.log 2 n + 1) → Fin 1 → RankSingleTrialRand n 1 F) ×
       (Fin (Nat.log 2 n + 1) → Fin 1 → RankSingleTrialRand n 1 F)) ×
      ((BenesPair n F ×
        ((idx : Fin (n - 1)) →
          EggsvSolveRand
            (paddedBlockCount (idx.1 + 1) (chosenBlockSize ω n (idx.1 + 1) (n - (idx.1 + 1))))
            (chosenBlockSize ω n (idx.1 + 1) (n - (idx.1 + 1))) F)) ×
       ((idx : Fin (n - 1)) →
          Fin (Nat.log 2 (n - (idx.1 + 1)) + 1) → Fin 1 →
            RankSingleTrialRand (n - (idx.1 + 1))
              (chosenBlockSize ω n (idx.1 + 1) (n - (idx.1 + 1))) F)) :=
  { toFun := fun r => ((r.rA0, r.rA1), ((r.θ_glob, r.slotB0), r.slotT))
    invFun := fun t => ⟨t.1.1, t.1.2, t.2.1.1, t.2.1.2, t.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

noncomputable instance instFintypeSnfAlgRand {ω : ℝ} {n : ℕ} {F : Type} [Fintype F] :
    Fintype (SnfAlgRand ω n F) :=
  let inst3 : Fintype ((idx : Fin (n - 1)) →
      EggsvSolveRand
        (paddedBlockCount (idx.1 + 1) (chosenBlockSize ω n (idx.1 + 1) (n - (idx.1 + 1))))
        (chosenBlockSize ω n (idx.1 + 1) (n - (idx.1 + 1))) F) :=
    @Pi.instFintype _ _ _ _ fun _ => inferInstance
  let inst4 : Fintype ((idx : Fin (n - 1)) →
      Fin (Nat.log 2 (n - (idx.1 + 1)) + 1) → Fin 1 →
        RankSingleTrialRand (n - (idx.1 + 1))
          (chosenBlockSize ω n (idx.1 + 1) (n - (idx.1 + 1))) F) :=
    @Pi.instFintype _ _ _ _ fun _ => inferInstance
  @Fintype.ofEquiv _ _
    (@instFintypeProd _ _ (@instFintypeProd _ _ inferInstance inferInstance)
      (@instFintypeProd _ _ (@instFintypeProd _ _ inferInstance inst3) inst4))
    (snfAlgRandEquiv ω n F).symm

instance instNonemptySnfAlgRand {ω : ℝ} {n : ℕ} {F : Type} [Nonempty F] :
    Nonempty (SnfAlgRand ω n F) := by
  let x := Classical.arbitrary F
  exact ⟨⟨fun _ _ => Classical.arbitrary _, fun _ _ => Classical.arbitrary _,
    (fun _ => x, fun _ => x),
    fun _ => (((fun _ => x, fun _ => x), fun _ => x), fun _ => (fun _ => x, fun _ => x)),
    fun _ _ _ => Classical.arbitrary _⟩⟩

/-- Lift a residue-field Beneš pair to `GR(p^2, d)` via `liftRing p f hf`. -/
private noncomputable def liftBenesPair {p n : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (θ : BenesPair n (ResField p f)) : BenesPair n (GaloisRing p 2 f) :=
  (fun i => liftRing p f hf (θ.1 i), fun i => liftRing p f hf (θ.2 i))

private theorem residue_benesMat_lift {p n : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (θ : Fin (benesParamCount n) → ResField p f) :
    (benesMat n (fun i => liftRing p f hf (θ i))).map (GaloisRing.residue p 2 f) =
      benesMat n θ := by
  rw [benesMat_map]
  congr 1
  funext i
  simp [Function.comp_apply]

/-- Continuation of Algorithm A1–A9 given the rank `a` computed in Step A2. -/
private noncomputable def snfModP2Cont {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    [Fact (Irreducible (f.map (Int.castRingHom (ZMod p))))]
    {ω c : ℝ} (hmm : HasMatMulBound (ResField p f) ω c) (hω : 2 ≤ ω)
    {n : ℕ} (hn : 1 ≤ n) (rand : SnfAlgRand ω n (ResField p f)) (a : ℕ) :
    FreeM (GaloisRingBBQuery p f n) (ℕ × ℕ × ℕ) :=
  -- Step A3: full rank mod p (k = n - a = 0)
  if hka : n - a = 0 then
    pure (n, 0, 0)
  -- Step A4: zero mod p (a = 0)
  else if ha0 : a = 0 then do
    let r1 ← compileFieldBBToGR applyA1BlockM (rankBinarySearchBBM hmm (le_refl 1) 1 rand.rA1)
    pure (0, r1, n - r1)
  -- Steps A5–A9: nontrivial splitting 0 < a < n
  else do
    have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
    have hk_pos : 0 < n - a := Nat.pos_of_ne_zero hka
    have ha_lt : a < n := by omega
    let idx : Fin (n - 1) := ⟨a - 1, by omega⟩
    let a' := idx.1 + 1
    let k := n - a'
    have hsum : a' + k = n := by omega
    have ha' : 1 ≤ a' := by omega
    have hk' : 0 < k := by omega
    have ht_bnds := chosenBlockSize_bounds hω hn ha' hk'
    let θ_gr := liftBenesPair hf rand.θ_glob
    let b ← compileFieldBBToGR (tOracleM hsum ha' ht_bnds.1 hmm θ_gr (rand.slotB0 idx))
      (rankBinarySearchBBM hmm ht_bnds.1 1 (rand.slotT idx))
    pure (a', b, k - b)

/-- Full Algorithm A1–A9 (`main.tex:1120-1177`) computing Smith normal form multiplicities
`(r₀, r₁, r₂)` modulo `p^2` in the working Galois-ring query monad `GaloisRingBBQuery p f n`. -/
noncomputable def snfModP2M {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    [Fact (Irreducible (f.map (Int.castRingHom (ZMod p))))]
    {ω c : ℝ} (hmm : HasMatMulBound (ResField p f) ω c) (hω : 2 ≤ ω)
    {n : ℕ} (hn : 1 ≤ n) (rand : SnfAlgRand ω n (ResField p f)) :
    FreeM (GaloisRingBBQuery p f n) (ℕ × ℕ × ℕ) := do
  -- Step A2: compute a = rank(A mod p)
  let a ← compileFieldBBToGR applyA0BlockM (rankBinarySearchBBM hmm (le_refl 1) 1 rand.rA0)
  snfModP2Cont hf hmm hω hn rand a

/-! ### Congruence and probability marginalization helpers -/

private theorem topLeftBlock_map_det_congr {a₁ a₂ k₁ k₂ n : ℕ} {R S : Type*} [CommRing S]
    (φ : R → S) (ha : a₁ = a₂) (h₁ : a₁ + k₁ = n) (h₂ : a₂ + k₂ = n)
    (M : Matrix (Fin n) (Fin n) R) :
    ((topLeftBlock h₁ M).map φ).det = ((topLeftBlock h₂ M).map φ).det := by
  subst ha
  have hk : k₁ = k₂ := by omega
  subst hk
  rfl

private theorem dividedSchur_rank_congr {p a₁ a₂ k₁ k₂ n : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) [Fact (Irreducible (f.map (Int.castRingHom (ZMod p))))]
    (ha : a₁ = a₂) (h₁ : a₁ + k₁ = n) (h₂ : a₂ + k₂ = n)
    (M : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) :
    (dividedSchur hf (topLeftBlock h₁ M) (topRightBlock h₁ M)
      (botLeftBlock h₁ M) (botRightBlock h₁ M)).rank =
    (dividedSchur hf (topLeftBlock h₂ M) (topRightBlock h₂ M)
      (botLeftBlock h₂ M) (botRightBlock h₂ M)).rank := by
  subst ha
  have hk : k₁ = k₂ := by omega
  subst hk
  rfl

private theorem failProb_congr_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (P : Ω₂ → Prop) :
    failProb (fun x : Ω₁ => P (e x)) = failProb P := by
  classical
  rw [failProb_eq_card_div, failProb_eq_card_div]
  have hcard : (Finset.univ.filter fun x : Ω₁ => ¬ P (e x)).card =
      (Finset.univ.filter fun y : Ω₂ => ¬ P y).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx; simpa using hx
    · intro a _ b _ hab; exact e.injective hab
    · intro y hy; exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩
  rw [hcard, Fintype.card_congr e]

private theorem failProb_pi_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (i₀ : ι) (P : α i₀ → Prop) :
    failProb (fun f : (i : ι) → α i => P (f i₀)) = failProb P := by
  classical
  let e : ((i : ι) → α i) ≃ α i₀ × ((j : {j : ι // j ≠ i₀}) → α j.1) :=
    { toFun := fun f => (f i₀, fun j => f j.1)
      invFun := fun p i => if h : i = i₀ then h ▸ p.1 else p.2 ⟨i, h⟩
      left_inv := fun f => funext fun i => by
        by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · simp
        · funext j; simp [j.2] }
  have hnonempty : Nonempty ((j : {j : ι // j ≠ i₀}) → α j.1) :=
    ⟨fun j => Classical.arbitrary (α j.1)⟩
  have heq : (fun f : (i : ι) → α i => P (f i₀)) = (fun f => P (e f).1) := rfl
  rw [heq, failProb_congr_equiv e (fun p => P p.1), failProb_prod_left]

private theorem failProb_triple_cond_le {Ω₁ Ω₂ Ω₃ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₃] [Nonempty Ω₁] [Nonempty Ω₂] [Nonempty Ω₃]
    (P₁ : Ω₁ → Prop) (P₂ : Ω₁ → Ω₂ → Prop) (P₃ : Ω₁ × Ω₂ → Ω₃ → Prop)
    {p₁ p₂ p₃ : ℝ} (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (h1 : failProb P₁ ≤ p₁)
    (h2 : ∀ x, P₁ x → failProb (fun y => P₂ x y) ≤ p₂)
    (h3 : ∀ xy, P₂ xy.1 xy.2 → failProb (fun z => P₃ xy z) ≤ p₃) :
    failProb (fun v : (Ω₁ × Ω₂) × Ω₃ => P₃ v.1 v.2) ≤ p₁ + p₂ + p₃ := by
  have hB := failProb_prod_cond_le P₁ P₂ hp₂ h2
  have hT := failProb_prod_cond_le (fun xy : Ω₁ × Ω₂ => P₂ xy.1 xy.2) P₃ hp₃ h3
  linarith

/-! ### Correctness and failure-probability bound of `snfModP2M` -/

/-- Failure-probability bound of `snfModP2M`: for any `A ∈ (ℤ/p²ℤ)^{n × n}` and any extension
`GR(p^2, d)` with residue field `|F| = p^d`, `snfModP2M` returns exact Smith normal form
multiplicities `HasSNFMultiplicities p A out.1 out.2.1 out.2.2` with failure probability at most
`snfFailNum n / |F|`. -/
theorem snfModP2M_failProb_le {p n : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    [Fact (Irreducible (f.map (Int.castRingHom (ZMod p))))]
    {ω c : ℝ} (hmm : HasMatMulBound (ResField p f) ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c)
    (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) :
    have : Finite (ResField p f) := finite_resField p f hf
    let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
    failProb (fun rand : SnfAlgRand ω n (ResField p f) =>
        let out := (snfModP2M hf hmm hω hn rand).eval
          (galoisRingBBOracle hf hirr (A.map (zmodToGaloisRing p f)))
        HasSNFMultiplicities p A out.1 out.2.1 out.2.2) ≤
      (snfFailNum n : ℝ) / (Fintype.card (ResField p f) : ℝ) := by
  have hfin : Finite (ResField p f) := finite_resField p f hf
  let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
  set A_ext := A.map (zmodToGaloisRing p f)
  set A₀ := A_ext.map (GaloisRing.residue p 2 f)
  set a₀ := A₀.rank
  have ha₀_le : a₀ ≤ n := rank_le_dim A₀
  have hcard_pos : (0 : ℝ) < (Fintype.card (ResField p f) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ResField p f)
  set η_rank : ℝ :=
    ((Nat.log 2 n + 1 : ℕ) : ℝ) * ((12 * n * Nat.clog 2 n + eggsvSolveFailNum n n + 1 : ℕ) : ℝ) /
      (Fintype.card (ResField p f) : ℝ)
  have hrank_bound : ∀ (m s : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (hs : 1 ≤ s) (hsm : s ≤ m)
      (M : Matrix (Fin m) (Fin m) (ResField p f)),
      failProb (fun r => (rankBinarySearchBBM hmm hs 1 r).eval (fieldBBOracle M) = M.rank) ≤
        η_rank := by
    intro m s hm hmn hs hsm M
    have hbb := (rank_by_binary_search_bb hmm hω hc hm hs hsm M 0 1).1
    refine hbb.trans ?_
    have hlog : ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hmn) 1
    have hmax : max (((rankPredFailNum m s : ℝ) / (Fintype.card (ResField p f) : ℝ)) ^ 1)
        ((1 : ℕ) * ((Fintype.card (ResField p f) : ℝ))⁻¹) ≤
        ((12 * n * Nat.clog 2 n + eggsvSolveFailNum n n + 1 : ℕ) : ℝ) /
          (Fintype.card (ResField p f) : ℝ) := by
      rw [pow_one, Nat.cast_one, one_mul, max_le_iff]
      constructor
      · apply div_le_div_of_nonneg_right _ hcard_pos.le
        have hle := rankPredFailNum_le_bound hm hmn hs (hsm.trans hmn)
        exact_mod_cast (by omega : rankPredFailNum m s ≤
          12 * n * Nat.clog 2 n + eggsvSolveFailNum n n + 1)
      · rw [← one_div]
        apply div_le_div_of_nonneg_right _ hcard_pos.le
        exact_mod_cast (by omega : 1 ≤ 12 * n * Nat.clog 2 n + eggsvSolveFailNum n n + 1)
    have hmul := mul_le_mul hlog hmax (by positivity) (by positivity)
    simpa only [η_rank, mul_div_assoc'] using hmul
  -- Define the 3 clean events on `SnfAlgRand`
  let E1 : SnfAlgRand ω n (ResField p f) → Prop := fun rand =>
    (rankBinarySearchBBM hmm (le_refl 1) 1 rand.rA0).eval (fieldBBOracle A₀) = a₀
  let E2 : SnfAlgRand ω n (ResField p f) → Prop := fun rand =>
    a₀ = 0 →
      (rankBinarySearchBBM hmm (le_refl 1) 1 rand.rA1).eval
        (fieldBBOracle (Matrix.of fun i j => divP p f hf (A_ext i j))) =
        (Matrix.of fun i j => divP p f hf (A_ext i j)).rank
  let E3 : SnfAlgRand ω n (ResField p f) → Prop := fun rand =>
    ∀ (ha0 : 0 < a₀) (han : a₀ < n),
      let idx : Fin (n - 1) := ⟨a₀ - 1, by omega⟩
      let a' := idx.1 + 1
      let k := n - a'
      have hsum : a' + k = n := by omega
      have ha' : 1 ≤ a' := by omega
      have hk' : 0 < k := by omega
      have ht_bnds := chosenBlockSize_bounds hω hn ha' hk'
      let θ_gr := liftBenesPair hf rand.θ_glob
      let A' := benesMat n θ_gr.1 * A_ext * benesMat n θ_gr.2
      let B := topLeftBlock hsum A'
      let C := topRightBlock hsum A'
      let D := botLeftBlock hsum A'
      let E := botRightBlock hsum A'
      let B₀ := B.map (GaloisRing.residue p 2 f)
      B₀.det ≠ 0 ∧
      (∀ R, (eggsvSolveTrialM hmm ha' ht_bnds.1 R (rand.slotB0 idx)).eval (fieldBBOracle B₀) =
        some (B₀⁻¹ * R)) ∧
      (rankBinarySearchBBM hmm ht_bnds.1 1 (rand.slotT idx)).eval
        (fieldBBOracle (dividedSchur hf B C D E)) = (dividedSchur hf B C D E).rank
  -- Show `E1 ∧ E2 ∧ E3` implies exact SNF multiplicities
  have himp : ∀ rand : SnfAlgRand ω n (ResField p f), E1 rand ∧ E2 rand ∧ E3 rand →
      let out := (snfModP2M hf hmm hω hn rand).eval (galoisRingBBOracle hf hirr A_ext)
      HasSNFMultiplicities p A out.1 out.2.1 out.2.2 := by
    intro rand ⟨h1, h2, h3⟩
    have ha_eval : (compileFieldBBToGR applyA0BlockM
        (rankBinarySearchBBM hmm (le_refl 1) 1 rand.rA0)).eval
        (galoisRingBBOracle hf hirr A_ext) = a₀ := by
      rw [eval_compileFieldBBToGR hf hirr A_ext A₀ applyA0BlockM
        (eval_applyA0BlockM hf hirr A_ext), h1]
    set P_gl : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f) :=
      benesGL n (liftBenesPair hf rand.θ_glob).1
    set Q_gl : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f) :=
      benesGL n (liftBenesPair hf rand.θ_glob).2
    set r1_val := (compileFieldBBToGR applyA1BlockM
      (rankBinarySearchBBM hmm (le_refl 1) 1 rand.rA1)).eval (galoisRingBBOracle hf hirr A_ext)
    by_cases hk0 : n - a₀ = 0
    · have hout : (snfModP2M hf hmm hω hn rand).eval (galoisRingBBOracle hf hirr A_ext) =
          snfAlgorithmOutput n a₀ r1_val 0 := by
        rw [snfModP2M, eval_bind, ha_eval, snfAlgorithmOutput_of_sub_eq_zero hk0]
        simp only [snfModP2Cont, dite_eq_left hk0, eval_pure]
      rw [hout]
      exact main_algorithm_correctness hf hd hirr A a₀ r1_val 0 P_gl Q_gl rfl
        (fun h0 => by omega) (fun _ hlt => by omega) (fun _ hlt => by omega)
    · by_cases ha0 : a₀ = 0
      · have hA0_zero : A₀ = 0 := by
          ext i j
          by_contra hne
          have hpos : 0 < A₀.rank := by
            have hmem : A₀.mulVecLin (Pi.single j 1) ≠ 0 := by
              intro hz
              have h0 := congrFun hz i
              exact hne (by simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h0)
            exact Module.finrank_pos_iff_exists_ne_zero.mpr
              ⟨⟨A₀.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩,
                fun h => hmem (congrArg Subtype.val h)⟩
          have : a₀ = A₀.rank := rfl
          omega
        have hr1_eq : r1_val = (Matrix.of fun i j => divP p f hf (A_ext i j)).rank := by
          dsimp only [r1_val]
          rw [eval_compileFieldBBToGR hf hirr A_ext _ applyA1BlockM
            (eval_applyA1BlockM hf hirr A_ext hA0_zero)]
          exact h2 ha0
        have hout : (snfModP2M hf hmm hω hn rand).eval (galoisRingBBOracle hf hirr A_ext) =
            snfAlgorithmOutput n a₀ r1_val 0 := by
          rw [snfModP2M, eval_bind, ha_eval, snfAlgorithmOutput_of_zero hk0 ha0]
          simp only [snfModP2Cont, dite_eq_right hk0, dite_eq_left ha0, eval_bind, eval_pure]
          rfl
        rw [hout]
        exact main_algorithm_correctness hf hd hirr A a₀ r1_val 0 P_gl Q_gl rfl
          (fun _ => hr1_eq) (fun hpos => by omega) (fun hpos => by omega)
      · have ha_pos : 0 < a₀ := Nat.pos_of_ne_zero ha0
        have ha_lt : a₀ < n := by omega
        set idx : Fin (n - 1) := ⟨a₀ - 1, by omega⟩
        have hidx_eq : idx.1 + 1 = a₀ := by dsimp only [idx]; omega
        have hsum : idx.1 + 1 + (n - (idx.1 + 1)) = n := by omega
        have ha' : 1 ≤ idx.1 + 1 := by omega
        have hk' : 0 < n - (idx.1 + 1) := by omega
        have ht_bnds := chosenBlockSize_bounds hω hn ha' hk'
        obtain ⟨hB_det, hB_solve, hT_rank⟩ := h3 ha_pos ha_lt
        set θ_gr := liftBenesPair hf rand.θ_glob
        set A' := benesMat n θ_gr.1 * A_ext * benesMat n θ_gr.2
        set B := topLeftBlock hsum A'
        set C := topRightBlock hsum A'
        set D := botLeftBlock hsum A'
        set E := botRightBlock hsum A'
        set B₀ := B.map (GaloisRing.residue p 2 f)
        have hrank_fb : ((Matrix.fromBlocks B C D E).map (GaloisRing.residue p 2 f)).rank =
            idx.1 + 1 := by
          let e : Fin (idx.1 + 1) ⊕ Fin (n - (idx.1 + 1)) ≃ Fin n :=
            finSumFinEquiv.trans (finCongr hsum)
          have hsub : (Matrix.fromBlocks B C D E).map (GaloisRing.residue p 2 f) =
              (A'.map (GaloisRing.residue p 2 f)).submatrix e e := by
            ext i j
            have h1 := congrFun (congrFun (reindexBlocks_fromBlocks_eq hsum A') (e i)) (e j)
            rw [reindexBlocks_apply] at h1
            change GaloisRing.residue p 2 f _ = GaloisRing.residue p 2 f (A' (e i) (e j))
            simpa [e] using congrArg (GaloisRing.residue p 2 f) h1
          rw [hsub, rank_submatrix_equiv]
          have hP_u : IsUnit ((benesMat n θ_gr.1).map (GaloisRing.residue p 2 f)) := by
            rw [benesMat_map]; exact isUnit_benesMat n _
          have hQ_u : IsUnit ((benesMat n θ_gr.2).map (GaloisRing.residue p 2 f)) := by
            rw [benesMat_map]; exact isUnit_benesMat n _
          simp only [A', Matrix.map_mul]
          rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u),
            Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hP_u)]
          exact hidx_eq.symm
        have hB₀_unit : IsUnit B₀ :=
          (Matrix.isUnit_iff_isUnit_det B₀).mpr (isUnit_iff_ne_zero.mpr hB_det)
        have hsolve_ok : ∀ R,
            B₀ * ((eggsvSolveTrialM hmm ha' ht_bnds.1 R (rand.slotB0 idx)).eval
              (fieldBBOracle B₀)).getD 0 = R := fun R => by
          rw [hB_solve R, Option.getD_some, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv B₀ ((Matrix.isUnit_iff_isUnit_det B₀).mp hB₀_unit),
            Matrix.one_mul]
        have hT_oracle : ∀ X,
            (tOracleM hsum ha' ht_bnds.1 hmm θ_gr (rand.slotB0 idx) X).eval
              (galoisRingBBOracle hf hirr A_ext) = dividedSchur hf B C D E * X := fun X => by
          rw [eval_tOracleM hf hirr hmm hsum ha' ht_bnds.1 A_ext θ_gr (rand.slotB0 idx) X]
          exact tOracle_correct hf hirr B C D E hB_det hrank_fb _ hsolve_ok X
        have hb_eval : (compileFieldBBToGR (tOracleM hsum ha' ht_bnds.1 hmm θ_gr (rand.slotB0 idx))
            (rankBinarySearchBBM hmm ht_bnds.1 1 (rand.slotT idx))).eval
            (galoisRingBBOracle hf hirr A_ext) = (dividedSchur hf B C D E).rank := by
          rw [eval_compileFieldBBToGR hf hirr A_ext (dividedSchur hf B C D E)
            (tOracleM hsum ha' ht_bnds.1 hmm θ_gr (rand.slotB0 idx)) hT_oracle]
          exact hT_rank
        have hmain := main_algorithm_correctness hf hd hirr A a₀ r1_val
          (dividedSchur hf B C D E).rank P_gl Q_gl rfl (fun h0 => (ha0 h0).elim)
          (fun _ _ => by
            have hdet_eq : ((topLeftBlock (by omega : a₀ + (n - a₀) = n) A').map
                (GaloisRing.residue p 2 f)).det = B₀.det :=
              topLeftBlock_map_det_congr (GaloisRing.residue p 2 f) hidx_eq.symm
                (by omega : a₀ + (n - a₀) = n) hsum A'
            change ((topLeftBlock (by omega : a₀ + (n - a₀) = n) A').map
              (GaloisRing.residue p 2 f)).det ≠ 0
            rw [hdet_eq]; exact hB_det)
          (fun _ _ => (dividedSchur_rank_congr hf hidx_eq.symm
            (by omega : a₀ + (n - a₀) = n) hsum A').symm)
        have hout : (snfModP2M hf hmm hω hn rand).eval (galoisRingBBOracle hf hirr A_ext) =
            snfAlgorithmOutput n a₀ r1_val (dividedSchur hf B C D E).rank := by
          rw [snfModP2M, eval_bind, ha_eval, snfAlgorithmOutput_of_pos_lt hk0 ha0]
          simp only [snfModP2Cont, dite_eq_right hk0, dite_eq_right ha0, eval_bind, eval_pure]
          change (idx.1 + 1,
            (compileFieldBBToGR (tOracleM hsum ha' ht_bnds.1 hmm θ_gr (rand.slotB0 idx))
              (rankBinarySearchBBM hmm ht_bnds.1 1 (rand.slotT idx))).eval
              (galoisRingBBOracle hf hirr A_ext),
            n - (idx.1 + 1) -
            (compileFieldBBToGR (tOracleM hsum ha' ht_bnds.1 hmm θ_gr (rand.slotB0 idx))
              (rankBinarySearchBBM hmm ht_bnds.1 1 (rand.slotT idx))).eval
              (galoisRingBBOracle hf hirr A_ext)) =
            (a₀, (dividedSchur hf B C D E).rank, n - a₀ - (dividedSchur hf B C D E).rank)
          rw [hb_eval]
          exact Prod.ext hidx_eq (Prod.ext rfl (by dsimp only; omega))
        rw [hout]; exact hmain
  -- Union bound over E1, E2, E3 via `snfAlgRandEquiv`
  refine (failProb_mono himp).trans ?_
  have hunion : failProb (fun rand => E1 rand ∧ E2 rand ∧ E3 rand) ≤
      failProb E1 + failProb E2 + failProb E3 := by
    have h1 := failProb_and_le E1 (fun rand => E2 rand ∧ E3 rand)
    have h2 := failProb_and_le E2 E3
    linarith
  have hfp1 : failProb E1 ≤ η_rank := by
    let e := snfAlgRandEquiv ω n (ResField p f)
    let P1 : (Fin (Nat.log 2 n + 1) → Fin 1 → RankSingleTrialRand n 1 (ResField p f)) → Prop :=
      fun r => (rankBinarySearchBBM hmm (le_refl 1) 1 r).eval (fieldBBOracle A₀) = a₀
    have heq : E1 = fun rand => P1 (e rand).1.1 := rfl
    rw [heq, failProb_congr_equiv e (fun t => P1 t.1.1),
      failProb_prod_left (fun u : _ × _ => P1 u.1), failProb_prod_left P1]
    exact hrank_bound n 1 hn le_rfl (le_refl 1) hn A₀
  have hfp2 : failProb E2 ≤ η_rank := by
    by_cases ha0 : a₀ = 0
    · let e := snfAlgRandEquiv ω n (ResField p f)
      set A₁ : Matrix (Fin n) (Fin n) (ResField p f) :=
        Matrix.of fun i j => divP p f hf (A_ext i j)
      let P2 : (Fin (Nat.log 2 n + 1) → Fin 1 → RankSingleTrialRand n 1 (ResField p f)) → Prop :=
        fun r => (rankBinarySearchBBM hmm (le_refl 1) 1 r).eval (fieldBBOracle A₁) = A₁.rank
      have heq : E2 = fun rand => P2 (e rand).1.2 := by
        funext rand; simp [E2, P2, e, snfAlgRandEquiv, ha0, A₁]
      rw [heq, failProb_congr_equiv e (fun t => P2 t.1.2),
        failProb_prod_left (fun u : _ × _ => P2 u.2), failProb_prod_right P2]
      exact hrank_bound n 1 hn le_rfl (le_refl 1) hn A₁
    · have h0 : failProb E2 = 0 := by
        classical
        rw [failProb_eq_card_div]
        have hempty : (Finset.univ.filter fun rand : SnfAlgRand ω n (ResField p f) => ¬ E2 rand) =
            ∅ := by ext rand; simp [E2, ha0]
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [h0]; positivity
  have hfp3 : failProb E3 ≤
      (12 * (n : ℝ) * (Nat.clog 2 n : ℝ)) / (Fintype.card (ResField p f) : ℝ) +
      (eggsvSolveFailNum n n : ℝ) / (Fintype.card (ResField p f) : ℝ) + η_rank := by
    by_cases hmid : 0 < a₀ ∧ a₀ < n
    · rcases hmid with ⟨ha_pos, ha_lt⟩
      set idx : Fin (n - 1) := ⟨a₀ - 1, by omega⟩
      have hidx_eq : idx.1 + 1 = a₀ := by dsimp only [idx]; omega
      have hsum : idx.1 + 1 + (n - (idx.1 + 1)) = n := by omega
      have ha' : 1 ≤ idx.1 + 1 := by omega
      have hk' : 0 < n - (idx.1 + 1) := by omega
      have ht_bnds := chosenBlockSize_bounds hω hn ha' hk'
      let e := snfAlgRandEquiv ω n (ResField p f)
      let GoodPre : BenesPair n (ResField p f) → Prop := fun θ =>
        let θ_gr := liftBenesPair hf θ
        ((topLeftBlock hsum (benesMat n θ_gr.1 * A_ext * benesMat n θ_gr.2)).map
          (GaloisRing.residue p 2 f)).det ≠ 0
      let GoodB0 : BenesPair n (ResField p f) →
          ((j : Fin (n - 1)) →
            EggsvSolveRand
              (paddedBlockCount (j.1 + 1) (chosenBlockSize ω n (j.1 + 1) (n - (j.1 + 1))))
              (chosenBlockSize ω n (j.1 + 1) (n - (j.1 + 1))) (ResField p f)) → Prop :=
        fun θ sB =>
          GoodPre θ ∧
          let θ_gr := liftBenesPair hf θ
          let B₀ := (topLeftBlock hsum (benesMat n θ_gr.1 * A_ext * benesMat n θ_gr.2)).map
            (GaloisRing.residue p 2 f)
          ∀ R, (eggsvSolveTrialM hmm ha' ht_bnds.1 R (sB idx)).eval (fieldBBOracle B₀) =
            some (B₀⁻¹ * R)
      let GoodAll :
          (BenesPair n (ResField p f) ×
            ((j : Fin (n - 1)) →
              EggsvSolveRand
                (paddedBlockCount (j.1 + 1) (chosenBlockSize ω n (j.1 + 1) (n - (j.1 + 1))))
                (chosenBlockSize ω n (j.1 + 1) (n - (j.1 + 1))) (ResField p f))) →
          ((j : Fin (n - 1)) →
            Fin (Nat.log 2 (n - (j.1 + 1)) + 1) → Fin 1 →
              RankSingleTrialRand (n - (j.1 + 1))
                (chosenBlockSize ω n (j.1 + 1) (n - (j.1 + 1))) (ResField p f)) → Prop :=
        fun pB sT =>
          GoodB0 pB.1 pB.2 ∧
          let θ_gr := liftBenesPair hf pB.1
          let A' := benesMat n θ_gr.1 * A_ext * benesMat n θ_gr.2
          let T := dividedSchur hf (topLeftBlock hsum A') (topRightBlock hsum A')
            (botLeftBlock hsum A') (botRightBlock hsum A')
          (rankBinarySearchBBM hmm ht_bnds.1 1 (sT idx)).eval (fieldBBOracle T) = T.rank
      have heq3 : E3 = fun rand => GoodAll (e rand).2.1 (e rand).2.2 := by
        funext rand
        exact propext
          ⟨fun h => let ⟨h1, h2, h3⟩ := h ha_pos ha_lt; ⟨⟨h1, h2⟩, h3⟩,
           fun ⟨⟨h1, h2⟩, h3⟩ _ _ => ⟨h1, h2, h3⟩⟩
      rw [heq3, failProb_congr_equiv e (fun t => GoodAll t.2.1 t.2.2),
        failProb_prod_right (fun v : _ × _ => GoodAll v.1 v.2)]
      have hcondT : ∀ pB, GoodB0 pB.1 pB.2 →
          failProb (fun sT => GoodAll pB sT) ≤ η_rank := by
        intro pB hGB
        let θ_gr := liftBenesPair hf pB.1
        let A' := benesMat n θ_gr.1 * A_ext * benesMat n θ_gr.2
        let T := dividedSchur hf (topLeftBlock hsum A') (topRightBlock hsum A')
          (botLeftBlock hsum A') (botRightBlock hsum A')
        have heqT : (fun sT => GoodAll pB sT) =
            (fun sT =>
              (rankBinarySearchBBM hmm ht_bnds.1 1 (sT idx)).eval (fieldBBOracle T) = T.rank) := by
          funext sT; simp [GoodAll, hGB, θ_gr, A', T]
        rw [heqT,
          failProb_pi_coord
            (α := fun j : Fin (n - 1) =>
              Fin (Nat.log 2 (n - (j.1 + 1)) + 1) → Fin 1 →
                RankSingleTrialRand (n - (j.1 + 1))
                  (chosenBlockSize ω n (j.1 + 1) (n - (j.1 + 1))) (ResField p f)) idx
            (fun r => (rankBinarySearchBBM hmm ht_bnds.1 1 r).eval (fieldBBOracle T) = T.rank)]
        exact hrank_bound (n - (idx.1 + 1)) (chosenBlockSize ω n (idx.1 + 1) (n - (idx.1 + 1)))
          hk' (by omega) ht_bnds.1 ht_bnds.2.2.1 T
      have hcondB : ∀ θ, GoodPre θ →
          failProb (fun sB => GoodB0 θ sB) ≤
            (eggsvSolveFailNum n n : ℝ) / (Fintype.card (ResField p f) : ℝ) := by
        intro θ hGP
        let θ_gr := liftBenesPair hf θ
        let B₀ := (topLeftBlock hsum (benesMat n θ_gr.1 * A_ext * benesMat n θ_gr.2)).map
          (GaloisRing.residue p 2 f)
        have heqB : (fun sB => GoodB0 θ sB) =
            (fun sB =>
              ∀ R, (eggsvSolveTrialM hmm ha' ht_bnds.1 R (sB idx)).eval (fieldBBOracle B₀) =
                some (B₀⁻¹ * R)) := by
          funext sB; simp [GoodB0, hGP, θ_gr, B₀]
        rw [heqB,
          failProb_pi_coord
            (α := fun j : Fin (n - 1) =>
              EggsvSolveRand
                (paddedBlockCount (j.1 + 1) (chosenBlockSize ω n (j.1 + 1) (n - (j.1 + 1))))
                (chosenBlockSize ω n (j.1 + 1) (n - (j.1 + 1))) (ResField p f)) idx
            (fun r => ∀ R, (eggsvSolveTrialM hmm ha' ht_bnds.1 R r).eval (fieldBBOracle B₀) =
              some (B₀⁻¹ * R))]
        have hunit : IsUnit B₀ :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hGP)
        refine (eggsvSolveTrialM_forall_rhs_failProb_le hmm ha' ht_bnds.1 B₀ hunit).trans ?_
        apply div_le_div_of_nonneg_right _ hcard_pos.le
        exact_mod_cast eggsvSolveFailNum_mono
          ((paddedBlockCount_le_self ha' ht_bnds.1).trans (by omega))
          (ht_bnds.2.1.trans (by omega))
      have hpre : failProb GoodPre ≤
          (12 * (n : ℝ) * (Nat.clog 2 n : ℝ)) / (Fintype.card (ResField p f) : ℝ) := by
        have hGP_eq : GoodPre = fun θ : BenesPair n (ResField p f) =>
            (leadingBlock (idx.1 + 1) (by omega)
              (benesMat n θ.1 * A₀ * benesMat n θ.2)).det ≠ 0 := by
          funext θ
          dsimp only [GoodPre]
          have hblk : (topLeftBlock hsum (benesMat n (liftBenesPair hf θ).1 * A_ext *
              benesMat n (liftBenesPair hf θ).2)).map (GaloisRing.residue p 2 f) =
              leadingBlock (idx.1 + 1) (by omega) (benesMat n θ.1 * A₀ * benesMat n θ.2) := by
            rw [topLeftBlock_eq_leadingBlock hsum]
            ext i j
            simp only [Matrix.map_apply, leadingBlock_apply]
            have hmul : (benesMat n (liftBenesPair hf θ).1 * A_ext *
                benesMat n (liftBenesPair hf θ).2).map (GaloisRing.residue p 2 f) =
                benesMat n θ.1 * A₀ * benesMat n θ.2 := by
              simp only [Matrix.map_mul, liftBenesPair, residue_benesMat_lift hf]; rfl
            have hij := congrFun (congrFun hmul ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
            simpa only [Matrix.map_apply] using hij
          rw [hblk]
        rw [hGP_eq]
        refine (precondsxs_benes_failProb_le A₀ (by omega : idx.1 + 1 ≤ A₀.rank)).trans ?_
        apply div_le_div_of_nonneg_right _ hcard_pos.le
        have ha_le' : ((idx.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : idx.1 + 1 ≤ n)
        have hc0 : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact failProb_triple_cond_le GoodPre GoodB0 GoodAll (by positivity) (by positivity)
        hpre hcondB hcondT
    · have h0 : failProb E3 = 0 := by
        classical
        rw [failProb_eq_card_div]
        have hempty : (Finset.univ.filter fun rand : SnfAlgRand ω n (ResField p f) => ¬ E3 rand) =
            ∅ := by
          ext rand; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_not]
          intro ha0 han; exact (hmid ⟨ha0, han⟩).elim
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [h0]; positivity
  have hsum_num : η_rank + η_rank +
      ((12 * (n : ℝ) * (Nat.clog 2 n : ℝ)) / (Fintype.card (ResField p f) : ℝ) +
       (eggsvSolveFailNum n n : ℝ) / (Fintype.card (ResField p f) : ℝ) + η_rank) ≤
      (snfFailNum n : ℝ) / (Fintype.card (ResField p f) : ℝ) := by
    have hEq : η_rank + η_rank +
        ((12 * (n : ℝ) * (Nat.clog 2 n : ℝ)) / (Fintype.card (ResField p f) : ℝ) +
         (eggsvSolveFailNum n n : ℝ) / (Fintype.card (ResField p f) : ℝ) + η_rank) =
        ((3 * (Nat.log 2 n + 1) * (12 * n * Nat.clog 2 n + eggsvSolveFailNum n n + 1) +
          12 * n * Nat.clog 2 n + eggsvSolveFailNum n n : ℕ) : ℝ) /
          (Fintype.card (ResField p f) : ℝ) := by
      simp only [η_rank]; push_cast; ring
    rw [hEq]
    apply div_le_div_of_nonneg_right _ hcard_pos.le
    rw [snfFailNum_eq]; push_cast; linarith
  linarith

/-! ### Pointwise worst-case (and expected) working-ring cost of `snfModP2M` -/

private theorem alg_step_init_sum {M n2 T1 T2 T3 : ℝ} (hM : 0 ≤ M) (hn2 : 0 ≤ n2)
    (h1 : T1 ≤ 12 * M * n2) (h2 : T2 ≤ 384 * M * n2) (h3 : T3 ≤ 120000 * M * n2) :
    T1 + T2 + T3 ≤ 120400 * M * n2 := by
  have hMn2 : 0 ≤ M * n2 := mul_nonneg hM hn2
  linarith

private theorem alg_rankT_combine {M r1 r2 r3 T1 T2 T3 : ℝ}
    (hM : 0 ≤ M) (hr2 : 0 ≤ r2) (hr3 : 0 ≤ r3)
    (h1 : T1 ≤ 7680000 * M * r1) (h2 : T2 ≤ 384 * M * r2) (h3 : T3 ≤ 240000 * M * r3) :
    T1 + T2 + T3 ≤ 7680000 * M * (r1 + r2 + r3) := by
  have hMr2 : 0 ≤ M * r2 := mul_nonneg hM hr2
  have hMr3 : 0 ≤ M * r3 := mul_nonneg hM hr3
  linarith

private theorem alg_branch_total {K raw n2 F nτ c1 c2 : ℝ}
    (hK : 0 ≤ K) (hn2 : 0 ≤ n2) (hunif : raw + n2 ≤ F * nτ)
    (hc1 : c1 ≤ 120400 * K * n2) (hc2 : c2 ≤ 7680000 * K * raw) :
    c1 + c2 ≤ 7680000 * K * F * nτ := by
  have hKn2 : 0 ≤ K * n2 := mul_nonneg hK hn2
  have hmul : 7680000 * K * (raw + n2) ≤ 7680000 * K * (F * nτ) :=
    mul_le_mul_of_nonneg_left hunif (by positivity)
  linarith

private theorem cost_rankSearchT_le {p n a' k t : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    [Fact (Irreducible (f.map (Int.castRingHom (ZMod p))))]
    {ω c L_factor : ℝ} (hmm : HasMatMulBound (ResField p f) ω c)
    (hω : 2 ≤ ω) (hc : 1 ≤ c) (hLf : 1 ≤ L_factor) (hn : 1 ≤ n)
    (hsum : a' + k = n) (ha' : 1 ≤ a') (hk' : 0 < k)
    (ht1 : 1 ≤ t) (hta : t ≤ a') (htk : t ≤ k)
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L : ℕ)
    (hL : (L : ℝ) ≤ L_factor * (n : ℝ))
    (θ_gr : BenesPair n (GaloisRing p 2 f))
    (rB0 : EggsvSolveRand (paddedBlockCount a' t) t (ResField p f))
    (rT : Fin (Nat.log 2 k + 1) → Fin 1 → RankSingleTrialRand k t (ResField p f)) :
    (((compileFieldBBToGR (tOracleM hsum ha' ht1 hmm θ_gr rB0)
      (rankBinarySearchBBM hmm ht1 1 rT)).cost
      (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) : ℕ) : ℝ) ≤
      7680000 * (L_factor * c * snfPolylog n) * rawSchurRankCost ω n a' k t := by
  have hP1 : 1 ≤ snfInnerPolylog n := one_le_snfInnerPolylog n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let B_T : ℝ := 480000 * L_factor * c * snfInnerPolylog n *
    ((n : ℝ) * (t : ℝ) + (a' : ℝ) * (n : ℝ) + (a' : ℝ) ^ 2 + (a' : ℝ) * (t : ℝ) ^ (ω - 1))
  have hBT_ge1 : 1 ≤ B_T := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) * (t : ℝ) := by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      nlinarith
    have h2 : 0 ≤ (a' : ℝ) * (n : ℝ) + (a' : ℝ) ^ 2 + (a' : ℝ) * (t : ℝ) ^ (ω - 1) := by positivity
    have h3 : (1 : ℝ) ≤ L_factor * c * snfInnerPolylog n := (le_triple_prod hLf hc hP1).1
    have h4 : 1 ≤ (L_factor * c * snfInnerPolylog n) *
        ((n : ℝ) * (t : ℝ) + (a' : ℝ) * (n : ℝ) + (a' : ℝ) ^ 2 + (a' : ℝ) * (t : ℝ) ^ (ω - 1)) :=
      one_le_mul_of_one_le_of_one_le h3 (by linarith)
    have hB_eq : B_T = 480000 * ((L_factor * c * snfInnerPolylog n) *
        ((n : ℝ) * (t : ℝ) + (a' : ℝ) * (n : ℝ) + (a' : ℝ) ^ 2 + (a' : ℝ) * (t : ℝ) ^ (ω - 1))) :=
      by dsimp only [B_T]; ring
    linarith
  have hceil_le : (Nat.ceil B_T : ℝ) ≤ 2 * B_T := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ B_T)
    linarith
  have ht_cost_nat : ∀ X,
      (tOracleM hsum ha' ht1 hmm θ_gr rB0 X).cost
        (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) ≤ Nat.ceil B_T := fun X => by
    have hR := cost_tOracleM_le hf hirr hmm hω hc hLf hsum ha' ht1 hta A L hL θ_gr rB0 X
    exact_mod_cast hR.trans (Nat.le_ceil B_T)
  have hcompT := cost_compileFieldBBToGR_fun_le hf hirr A L (Nat.ceil B_T)
    (tOracleM hsum ha' ht1 hmm θ_gr rB0) ht_cost_nat (rankBinarySearchBBM hmm ht1 1 rT)
  have hcoreT := cost_rankBinarySearchBBM_fun_le hmm hω hc hk' ht1 htk
    (fun X => (tOracleM hsum ha' ht1 hmm θ_gr rB0 X).eval (galoisRingBBOracle hf hirr A))
    (Nat.ceil B_T) 1 rT
  refine (show (_ : ℝ) ≤ _ by exact_mod_cast hcompT).trans (hcoreT.trans ?_)
  rw [rankSearchBBCost_eq, rawSchurRankCost_eq_sum, snfPolylog_eq]
  dsimp only
  rw [Nat.cast_one, mul_one]
  let qk := paddedBlockCount k t
  have hspec_k := paddedBlockCount_spec hk' ht1
  have hqkt_le : qk * t ≤ 2 * k := by
    have h2 : qk * t ≤ k + t - 1 := hspec_k.2.2
    omega
  have hqk_le : qk ≤ 2 * n := (paddedBlockCount_le_self hk' ht1).trans (by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hqk_div : (qk : ℝ) ≤ 2 * ((k : ℝ) / (t : ℝ)) := by
    rw [show 2 * ((k : ℝ) / (t : ℝ)) = (2 * (k : ℝ)) / (t : ℝ) by ring, le_div_iff₀ ht_pos]
    exact_mod_cast hqkt_le
  have hlog_k : ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (by omega : k ≤ n)) 1
  have hterm1 : 4 * (qk : ℝ) * (Nat.ceil B_T : ℝ) ≤
      7680000 * (L_factor * c * snfInnerPolylog n) *
        ((k : ℝ) / (t : ℝ) *
          ((n : ℝ) * (t : ℝ) + (a' : ℝ) * (n : ℝ) + (a' : ℝ) ^ 2 +
            (a' : ℝ) * (t : ℝ) ^ (ω - 1))) := by
    have h1 : 4 * (qk : ℝ) * (Nat.ceil B_T : ℝ) ≤ 4 * (2 * ((k : ℝ) / (t : ℝ))) * (2 * B_T) :=
      mul_le_mul (by linarith) hceil_le (by positivity) (by positivity)
    have h2 : 4 * (2 * ((k : ℝ) / (t : ℝ))) * (2 * B_T) =
        7680000 * (L_factor * c * snfInnerPolylog n) *
          ((k : ℝ) / (t : ℝ) *
            ((n : ℝ) * (t : ℝ) + (a' : ℝ) * (n : ℝ) + (a' : ℝ) ^ 2 +
              (a' : ℝ) * (t : ℝ) ^ (ω - 1))) := by
      dsimp only [B_T]; ring
    linarith
  have hterm2 : 384 * (k : ℝ) ^ 2 * ((Nat.clog 2 (2 * k) + 1 : ℕ) : ℝ) ≤
      384 * (L_factor * c * snfInnerPolylog n) * (k : ℝ) ^ 2 := by
    have hcl := clog_le_snfInnerPolylog (by omega : 2 * k ≤ 2 * n)
    have hLc : 1 ≤ L_factor * c := by nlinarith
    have h1 : (k : ℝ) ^ 2 * ((Nat.clog 2 (2 * k) + 1 : ℕ) : ℝ) ≤
        (k : ℝ) ^ 2 * snfInnerPolylog n :=
      mul_le_mul_of_nonneg_left hcl (by positivity)
    have h2 : (k : ℝ) ^ 2 * snfInnerPolylog n ≤
        (L_factor * c) * ((k : ℝ) ^ 2 * snfInnerPolylog n) := by
      have hnn : 0 ≤ (k : ℝ) ^ 2 * snfInnerPolylog n := mul_nonneg (sq_nonneg _) (by linarith)
      exact le_mul_of_one_le_left hnn hLc
    have hrhs : 384 * ((L_factor * c) * ((k : ℝ) ^ 2 * snfInnerPolylog n)) =
        384 * (L_factor * c * snfInnerPolylog n) * (k : ℝ) ^ 2 := by ring
    linarith
  have hterm3 : 120000 * (qk : ℝ) * ((4 + Nat.clog 2 qk : ℕ) : ℝ) ^ 2 *
      ((Nat.clog 2 (qk + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 qk + 1 : ℕ) : ℝ) *
      (c * (t : ℝ) ^ ω) ≤
      240000 * (L_factor * c * snfInnerPolylog n) * ((k : ℝ) * (t : ℝ) ^ (ω - 1)) := by
    have hpow : (t : ℝ) ^ ω = (t : ℝ) * (t : ℝ) ^ (ω - 1) := by
      conv_lhs => rw [show ω = 1 + (ω - 1) by ring, Real.rpow_add ht_pos, Real.rpow_one]
    have hqtR : ((qk * t : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hqkt_le
    have hq_pow : (qk : ℝ) * (c * (t : ℝ) ^ ω) ≤ 2 * (k : ℝ) * (c * (t : ℝ) ^ (ω - 1)) := by
      rw [hpow]
      have h1 : (qk : ℝ) * (c * ((t : ℝ) * (t : ℝ) ^ (ω - 1))) =
          ((qk * t : ℕ) : ℝ) * (c * (t : ℝ) ^ (ω - 1)) := by push_cast; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hqtR (by positivity)
    have hpoly := polylog_q_le_snfInnerPolylog hqk_le
    have hmul := mul_le_mul hpoly hq_pow (by positivity) (by positivity)
    have hnn : 0 ≤ snfInnerPolylog n * (2 * (k : ℝ) * (c * (t : ℝ) ^ (ω - 1))) := by positivity
    have hscale : snfInnerPolylog n * (2 * (k : ℝ) * (c * (t : ℝ) ^ (ω - 1))) ≤
        L_factor * (snfInnerPolylog n * (2 * (k : ℝ) * (c * (t : ℝ) ^ (ω - 1)))) :=
      le_mul_of_one_le_left hnn hLf
    have hlhs : 120000 * (qk : ℝ) * ((4 + Nat.clog 2 qk : ℕ) : ℝ) ^ 2 *
          ((Nat.clog 2 (qk + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 qk + 1 : ℕ) : ℝ) *
          (c * (t : ℝ) ^ ω) =
        120000 * ((((4 + Nat.clog 2 qk : ℕ) : ℝ) ^ 2 *
          ((Nat.clog 2 (qk + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 qk + 1 : ℕ) : ℝ)) *
          ((qk : ℝ) * (c * (t : ℝ) ^ ω))) := by ring
    have hrhs : 120000 * (L_factor * (snfInnerPolylog n *
          (2 * (k : ℝ) * (c * (t : ℝ) ^ (ω - 1))))) =
        240000 * (L_factor * c * snfInnerPolylog n) * ((k : ℝ) * (t : ℝ) ^ (ω - 1)) := by ring
    linarith
  have hsum_in := alg_rankT_combine (by positivity) (by positivity) (by positivity)
    hterm1 hterm2 hterm3
  have hmul := mul_le_mul hlog_k hsum_in (by positivity) (by positivity)
  have hrhs : ((Nat.log 2 n + 1 : ℕ) : ℝ) *
        (7680000 * (L_factor * c * snfInnerPolylog n) *
          ((k : ℝ) / (t : ℝ) *
            ((n : ℝ) * (t : ℝ) + (a' : ℝ) * (n : ℝ) + (a' : ℝ) ^ 2 +
              (a' : ℝ) * (t : ℝ) ^ (ω - 1)) +
            (k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) ^ (ω - 1))) =
      7680000 * (L_factor * c * (((Nat.log 2 n + 1 : ℕ) : ℝ) * snfInnerPolylog n)) *
        ((k : ℝ) / (t : ℝ) *
          ((n : ℝ) * (t : ℝ) + (a' : ℝ) * (n : ℝ) + (a' : ℝ) ^ 2 +
            (a' : ℝ) * (t : ℝ) ^ (ω - 1)) +
          (k : ℝ) ^ 2 + (k : ℝ) * (t : ℝ) ^ (ω - 1)) := by ring
  linarith

/-- Unconditional pointwise worst-case cost of `snfModP2M` over the working Galois ring
`GR(p^2, d)` (valid for EVERY random outcome `rand` and EVERY matrix `A`):
at most `mainSnfWorkingCost ω c L_factor n = softO(n^{3 - 1/(ω - 1)})`. -/
theorem cost_snfModP2M_le {p n : ℕ} [Fact p.Prime] {f : ℤ[X]}
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    [Fact (Irreducible (f.map (Int.castRingHom (ZMod p))))]
    {ω c L_factor : ℝ} (hmm : HasMatMulBound (ResField p f) ω c)
    (hω : 2 ≤ ω) (hc : 1 ≤ c) (hLf : 1 ≤ L_factor) (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) (L : ℕ)
    (hL : (L : ℝ) ≤ L_factor * (n : ℝ)) (rand : SnfAlgRand ω n (ResField p f)) :
    (((snfModP2M hf hmm hω hn rand).cost (galoisRingBBOracle hf hirr A)
      (galoisRingBBWeight L) : ℕ) : ℝ) ≤ mainSnfWorkingCost ω c L_factor n := by
  have hP1 : 1 ≤ snfInnerPolylog n := one_le_snfInnerPolylog n
  have hP_nn : 0 ≤ snfInnerPolylog n := by linarith
  have hlog_nn : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by positivity
  have hpoly_nn : 0 ≤ snfPolylog n := mul_nonneg hlog_nn hP_nn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hτ_ge2 : 2 ≤ snfExponent ω := two_le_snfExponent hω
  have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ snfExponent ω := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; exact hτ_ge2)
  -- Helper bound for Step A2 (and Step A4) rank search on `n × n` with `s = 1` and `L_blk = L + 2n`
  have hstep_init : ∀ (applyBlk : Matrix (Fin n) (Fin 1) (ResField p f) →
        FreeM (GaloisRingBBQuery p f n) (Matrix (Fin n) (Fin 1) (ResField p f)))
      (hcb : ∀ X, (applyBlk X).cost (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) ≤
        L + 2 * n)
      (r : Fin (Nat.log 2 n + 1) → Fin 1 → RankSingleTrialRand n 1 (ResField p f)),
      (((compileFieldBBToGR applyBlk (rankBinarySearchBBM hmm (le_refl 1) 1 r)).cost
        (galoisRingBBOracle hf hirr A) (galoisRingBBWeight L) : ℕ) : ℝ) ≤
        120400 * (L_factor * c * snfPolylog n) * (n : ℝ) ^ 2 := by
    intro applyBlk hcb r
    have hcomp := cost_compileFieldBBToGR_fun_le hf hirr A L (L + 2 * n) applyBlk hcb
      (rankBinarySearchBBM hmm (le_refl 1) 1 r)
    have hcore := cost_rankBinarySearchBBM_fun_le hmm hω hc hn (le_refl 1) hn
      (fun X => (applyBlk X).eval (galoisRingBBOracle hf hirr A)) (L + 2 * n) 1 r
    refine (show (_ : ℝ) ≤ _ by exact_mod_cast hcomp).trans (hcore.trans ?_)
    rw [rankSearchBBCost_eq, snfPolylog_eq]
    dsimp only
    rw [paddedBlockCount_one, Nat.cast_one, mul_one, Real.one_rpow, mul_one]
    have hterm1 : 4 * (n : ℝ) * ((L + 2 * n : ℕ) : ℝ) ≤
        12 * (L_factor * c * snfInnerPolylog n) * (n : ℝ) ^ 2 := by
      have h1 : (L : ℝ) + 2 * (n : ℝ) ≤ 3 * L_factor * (n : ℝ) := by nlinarith
      have h2 : 4 * (n : ℝ) * ((L : ℝ) + 2 * (n : ℝ)) ≤ 12 * L_factor * (n : ℝ) ^ 2 := by nlinarith
      have hcP : 1 ≤ c * snfInnerPolylog n := by nlinarith
      have hLfn2 : 0 ≤ L_factor * (n : ℝ) ^ 2 := by positivity
      have h3 : L_factor * (n : ℝ) ^ 2 ≤ (c * snfInnerPolylog n) * (L_factor * (n : ℝ) ^ 2) :=
        le_mul_of_one_le_left hLfn2 hcP
      have hrhs : 12 * ((c * snfInnerPolylog n) * (L_factor * (n : ℝ) ^ 2)) =
          12 * (L_factor * c * snfInnerPolylog n) * (n : ℝ) ^ 2 := by ring
      push_cast; linarith
    have hterm2 : 384 * (n : ℝ) ^ 2 * ((Nat.clog 2 (2 * n) + 1 : ℕ) : ℝ) ≤
        384 * (L_factor * c * snfInnerPolylog n) * (n : ℝ) ^ 2 := by
      have hlog := clog_le_snfInnerPolylog (le_refl (2 * n))
      have hLc : 1 ≤ L_factor * c := by nlinarith
      have h1 : (n : ℝ) ^ 2 * ((Nat.clog 2 (2 * n) + 1 : ℕ) : ℝ) ≤
          (n : ℝ) ^ 2 * snfInnerPolylog n :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have h2 : (n : ℝ) ^ 2 * snfInnerPolylog n ≤
          (L_factor * c) * ((n : ℝ) ^ 2 * snfInnerPolylog n) :=
        le_mul_of_one_le_left (by positivity) hLc
      have hrhs : 384 * ((L_factor * c) * ((n : ℝ) ^ 2 * snfInnerPolylog n)) =
          384 * (L_factor * c * snfInnerPolylog n) * (n : ℝ) ^ 2 := by ring
      linarith
    have hterm3 : 120000 * (n : ℝ) * ((4 + Nat.clog 2 n : ℕ) : ℝ) ^ 2 *
        ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 n + 1 : ℕ) : ℝ) * c ≤
        120000 * (L_factor * c * snfInnerPolylog n) * (n : ℝ) ^ 2 := by
      have hpoly := polylog_q_le_snfInnerPolylog (by omega : n ≤ 2 * n)
      have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h1 := mul_le_mul hpoly (mul_le_mul_of_nonneg_right hn_sq (by positivity : (0 : ℝ) ≤ c))
        (by positivity) (by positivity)
      have h2 : snfInnerPolylog n * ((n : ℝ) ^ 2 * c) ≤
          L_factor * (snfInnerPolylog n * ((n : ℝ) ^ 2 * c)) :=
        le_mul_of_one_le_left (by positivity) hLf
      have hlhs : 120000 * (n : ℝ) * ((4 + Nat.clog 2 n : ℕ) : ℝ) ^ 2 *
            ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 n + 1 : ℕ) : ℝ) * c =
          120000 * ((((4 + Nat.clog 2 n : ℕ) : ℝ) ^ 2 *
            ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 n + 1 : ℕ) : ℝ)) *
            ((n : ℝ) * c)) := by ring
      have hrhs : 120000 * (L_factor * (snfInnerPolylog n * ((n : ℝ) ^ 2 * c))) =
          120000 * (L_factor * c * snfInnerPolylog n) * (n : ℝ) ^ 2 := by ring
      linarith
    have hsum := alg_step_init_sum (by positivity) (by positivity) hterm1 hterm2 hterm3
    have hmul := mul_le_mul_of_nonneg_left hsum hlog_nn
    have hrhs : ((Nat.log 2 n + 1 : ℕ) : ℝ) *
          (120400 * (L_factor * c * snfInnerPolylog n) * (n : ℝ) ^ 2) =
        120400 * (L_factor * c * (((Nat.log 2 n + 1 : ℕ) : ℝ) * snfInnerPolylog n)) *
          (n : ℝ) ^ 2 := by ring
    linarith
  simp only [snfModP2M, cost_bind]
  set a := (compileFieldBBToGR applyA0BlockM
    (rankBinarySearchBBM hmm (le_refl 1) 1 rand.rA0)).eval (galoisRingBBOracle hf hirr A)
  have hcA0 := hstep_init applyA0BlockM (fun X => le_of_eq (cost_applyA0BlockM hf hirr A L X))
    rand.rA0
  have h5_ge : (5 : ℝ) ≤ 5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2) := by
    have h1 : 0 ≤ (2 : ℝ) ^ (ω - 1) := by positivity
    have h2 : 0 ≤ (2 : ℝ) ^ (ω - 2) := by positivity
    linarith
  unfold snfModP2Cont
  split_ifs with hka ha0
  · -- Branch A3: k = n - a = 0
    simp only [cost_pure, add_zero]
    refine hcA0.trans ?_
    rw [mainSnfWorkingCost_eq]
    have hbase := mul_le_mul_of_nonneg_left hn2_le (show 0 ≤ 120400 * (L_factor * c * snfPolylog n)
      by positivity)
    have hbase_nn : 0 ≤ (L_factor * c * snfPolylog n) * (n : ℝ) ^ snfExponent ω := by positivity
    have hscale : 120400 * (L_factor * c * snfPolylog n) * (n : ℝ) ^ snfExponent ω ≤
        7680000 * (L_factor * c * snfPolylog n) *
          (5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) * (n : ℝ) ^ snfExponent ω := by
      have : 5 * ((L_factor * c * snfPolylog n) * (n : ℝ) ^ snfExponent ω) ≤
          (5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) *
            ((L_factor * c * snfPolylog n) * (n : ℝ) ^ snfExponent ω) :=
        mul_le_mul_of_nonneg_right h5_ge hbase_nn
      linarith
    have hrhs : 7680000 * (L_factor * c * snfPolylog n) *
          (5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) * (n : ℝ) ^ snfExponent ω =
        7680000 * L_factor * c * snfPolylog n *
          (5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) * (n : ℝ) ^ snfExponent ω := by ring
    linarith
  · -- Branch A4: a = 0
    simp only [cost_bind, cost_pure, add_zero, Nat.cast_add]
    have hcA1 := hstep_init applyA1BlockM (fun X => le_of_eq (cost_applyA1BlockM hf hirr A L X))
      rand.rA1
    rw [mainSnfWorkingCost_eq]
    have hbase := mul_le_mul_of_nonneg_left hn2_le (show 0 ≤ 240800 * (L_factor * c * snfPolylog n)
      by positivity)
    have hbase_nn : 0 ≤ (L_factor * c * snfPolylog n) * (n : ℝ) ^ snfExponent ω := by positivity
    have hscale : 240800 * (L_factor * c * snfPolylog n) * (n : ℝ) ^ snfExponent ω ≤
        7680000 * (L_factor * c * snfPolylog n) *
          (5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) * (n : ℝ) ^ snfExponent ω := by
      have : 5 * ((L_factor * c * snfPolylog n) * (n : ℝ) ^ snfExponent ω) ≤
          (5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) *
            ((L_factor * c * snfPolylog n) * (n : ℝ) ^ snfExponent ω) :=
        mul_le_mul_of_nonneg_right h5_ge hbase_nn
      linarith
    have hrhs : 7680000 * (L_factor * c * snfPolylog n) *
          (5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) * (n : ℝ) ^ snfExponent ω =
        7680000 * L_factor * c * snfPolylog n *
          (5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) * (n : ℝ) ^ snfExponent ω := by ring
    linarith
  · -- Branch A5–A9: 0 < a < n
    simp only [cost_bind, cost_pure, add_zero, Nat.cast_add]
    let idx : Fin (n - 1) := ⟨a - 1, by omega⟩
    let a' := idx.1 + 1
    let k := n - a'
    have hsum : a' + k = n := by omega
    have ha' : 1 ≤ a' := by omega
    have hk' : 0 < k := by omega
    let t := chosenBlockSize ω n a' k
    have ht_bnds := chosenBlockSize_bounds hω hn ha' hk'
    have hT_le := cost_rankSearchT_le hf hirr hmm hω hc hLf hn hsum ha' hk' ht_bnds.1 ht_bnds.2.1
      ht_bnds.2.2.1 A L hL (liftBenesPair hf rand.θ_glob) (rand.slotB0 idx) (rand.slotT idx)
    have hunif := uniform_complexity_bound hω hn hsum
    have htotal_eq : totalSchurCost ω n a' k = rawSchurRankCost ω n a' k t + (n : ℝ) ^ 2 :=
      totalSchurCost_of_ne_zero ω (by omega : a' ≠ 0) (by omega : k ≠ 0)
    rw [htotal_eq] at hunif
    rw [mainSnfWorkingCost_eq]
    have hfin := alg_branch_total (show 0 ≤ L_factor * c * snfPolylog n by positivity)
      (by positivity) hunif hcA0 hT_le
    have hrhs : 7680000 * (L_factor * c * snfPolylog n) *
          (5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) * (n : ℝ) ^ snfExponent ω =
        7680000 * L_factor * c * snfPolylog n *
          (5 + (2 : ℝ) ^ (ω - 1) + (2 : ℝ) ^ (ω - 2)) * (n : ℝ) ^ snfExponent ω := by ring
    linarith

/-! ### Theorem 7.3 (`thm:main-complexity`) and Unconditional `ω = 3` Corollary -/

/-- **Theorem 7.3 (`thm:main-complexity`, `main.tex:1350-1373`)**:
Let `p` be prime, `n ≥ 1`, `ε > 0`, `A ∈ (ℤ/p²ℤ)^{n × n}` with matrix-vector product cost
`L ≤ L_factor * n` (`1 ≤ L_factor`), and `HasUniformMatMulBound p ω c` (`ω ≥ 2`, `c ≥ 1`).
Then over an explicit unramified Galois ring `Rhat = GR(p^2, d)` of degree
`d = Nat.log p (Nat.ceil (snfFailNum n / ε)) + 1 = O(log n + log(1/ε))`, Algorithm A1–A9
(`snfModP2M`) and its base-ring compilation `compileGaloisRingToBase hf (snfModP2M ...)` satisfy:
1. **(Monte Carlo correctness)** both algorithms return the exact Smith normal form multiplicities
   `(r₀, r₁, r₂)` of `A` modulo `p^2` with failure probability at most `ε`;
2. **(Working-ring complexity)** expected (and worst-case) cost over `Rhat = GR(p^2, d)` is at
   most `mainSnfWorkingCost ω c L_factor n = O(L_factor * c * polylog(n) * n^{3 - 1/(ω - 1)})`;
3. **(Base-ring complexity)** expected (and worst-case) cost over the base ring `R = ℤ/p²ℤ` is at
   most `galoisRingSimFactor p d * mainSnfWorkingCost ω c L_factor n`, where
   `galoisRingSimFactor p d = O(d^3 log p)` adds only polylogarithmic overhead for fixed `p`. -/
theorem main_snf_complexity {p n : ℕ} [Fact p.Prime]
    {ω c L_factor ε : ℝ} (humm : HasUniformMatMulBound p ω c)
    (hω : 2 ≤ ω) (hc : 1 ≤ c) (hLf : 1 ≤ L_factor) (hn : 1 ≤ n) (hε : 0 < ε)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) (L : ℕ)
    (hL : (L : ℝ) ≤ L_factor * (n : ℝ)) :
    let d := Nat.log p (Nat.ceil ((snfFailNum n : ℝ) / ε)) + 1
    ∃ (f : ℤ[X]) (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))),
      f.natDegree = d ∧
      have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      have : Finite (ResField p f) := finite_resField p f hf
      let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
      let algGR := fun rand : SnfAlgRand ω n (ResField p f) =>
        snfModP2M hf (humm.2 f hf hirr) hω hn rand
      let algBase := fun rand : SnfAlgRand ω n (ResField p f) =>
        compileGaloisRingToBase hf (algGR rand)
      let A_ext := A.map (zmodToGaloisRing p f)
      failProb (fun rand =>
        let out := (algGR rand).eval (galoisRingBBOracle hf hirr A_ext)
        HasSNFMultiplicities p A out.1 out.2.1 out.2.2) ≤ ε ∧
      expectedCost algGR (galoisRingBBOracle hf hirr A_ext) (galoisRingBBWeight L) ≤
        mainSnfWorkingCost ω c L_factor n ∧
      failProb (fun rand =>
        let out := (algBase rand).eval (baseRingBBOracle A)
        HasSNFMultiplicities p A out.1 out.2.1 out.2.2) ≤ ε ∧
      expectedCost algBase (baseRingBBOracle A) (baseRingBBWeight L) ≤
        (galoisRingSimFactor p d : ℝ) * mainSnfWorkingCost ω c L_factor n := by
  intro d
  have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨f, hf, hdeg, hirr⟩ := exists_monic_irreducible_mod_p p d hd
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  have hfin : Finite (ResField p f) := finite_resField p f hf
  let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
  have hcard : Fintype.card (ResField p f) = p ^ d := by
    rw [← Nat.card_eq_fintype_card, ← hdeg]
    exact GaloisRing.natCard_adjoinRoot hf
  have hF_ge : (snfFailNum n : ℝ) / ε ≤ (Fintype.card (ResField p f) : ℝ) := by
    rw [hcard]
    have hlt : Nat.ceil ((snfFailNum n : ℝ) / ε) < p ^ d :=
      Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
  have hcard_pos : (0 : ℝ) < (Fintype.card (ResField p f) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ResField p f)
  have hfp_GR : failProb (fun rand : SnfAlgRand ω n (ResField p f) =>
      let out := (snfModP2M hf (humm.2 f hf hirr) hω hn rand).eval
        (galoisRingBBOracle hf hirr (A.map (zmodToGaloisRing p f)))
      HasSNFMultiplicities p A out.1 out.2.1 out.2.2) ≤ ε := by
    refine (snfModP2M_failProb_le hf (by omega) hirr (humm.2 f hf hirr) hω hc hn A).trans ?_
    rw [div_le_iff₀ hcard_pos]
    have := (div_le_iff₀ hε).mp hF_ge
    linarith
  have hcost_GR_pt : ∀ rand : SnfAlgRand ω n (ResField p f),
      (((snfModP2M hf (humm.2 f hf hirr) hω hn rand).cost
        (galoisRingBBOracle hf hirr (A.map (zmodToGaloisRing p f)))
        (galoisRingBBWeight L) : ℕ) : ℝ) ≤ mainSnfWorkingCost ω c L_factor n :=
    fun rand => cost_snfModP2M_le hf hirr (humm.2 f hf hirr) hω hc hLf hn
      (A.map (zmodToGaloisRing p f)) L hL rand
  have hexp_GR : expectedCost (fun rand => snfModP2M hf (humm.2 f hf hirr) hω hn rand)
      (galoisRingBBOracle hf hirr (A.map (zmodToGaloisRing p f))) (galoisRingBBWeight L) ≤
      mainSnfWorkingCost ω c L_factor n :=
    expectedCost_le _ _ _ _ hcost_GR_pt
  have hfp_Base : failProb (fun rand : SnfAlgRand ω n (ResField p f) =>
      let out := (compileGaloisRingToBase hf
        (snfModP2M hf (humm.2 f hf hirr) hω hn rand)).eval (baseRingBBOracle A)
      HasSNFMultiplicities p A out.1 out.2.1 out.2.2) ≤ ε := by
    have heq : (fun rand : SnfAlgRand ω n (ResField p f) =>
        let out := (compileGaloisRingToBase hf
          (snfModP2M hf (humm.2 f hf hirr) hω hn rand)).eval (baseRingBBOracle A)
        HasSNFMultiplicities p A out.1 out.2.1 out.2.2) =
        (fun rand : SnfAlgRand ω n (ResField p f) =>
          let out := (snfModP2M hf (humm.2 f hf hirr) hω hn rand).eval
            (galoisRingBBOracle hf hirr (A.map (zmodToGaloisRing p f)))
          HasSNFMultiplicities p A out.1 out.2.1 out.2.2) := by
      funext rand
      simp only [eval_compileGaloisRingToBase hf hirr A]
    rw [heq]; exact hfp_GR
  have hcost_Base_pt : ∀ rand : SnfAlgRand ω n (ResField p f),
      (((compileGaloisRingToBase hf (snfModP2M hf (humm.2 f hf hirr) hω hn rand)).cost
        (baseRingBBOracle A) (baseRingBBWeight L) : ℕ) : ℝ) ≤
        (galoisRingSimFactor p d : ℝ) * mainSnfWorkingCost ω c L_factor n := by
    intro rand
    have hsim := cost_compileGaloisRingToBase_le hf hirr A L
      (snfModP2M hf (humm.2 f hf hirr) hω hn rand)
    rw [hdeg] at hsim
    have hsimR : (((compileGaloisRingToBase hf (snfModP2M hf (humm.2 f hf hirr) hω hn rand)).cost
        (baseRingBBOracle A) (baseRingBBWeight L) : ℕ) : ℝ) ≤
        (galoisRingSimFactor p d : ℝ) *
          (((snfModP2M hf (humm.2 f hf hirr) hω hn rand).cost
            (galoisRingBBOracle hf hirr (A.map (zmodToGaloisRing p f)))
            (galoisRingBBWeight L) : ℕ) : ℝ) := by
      exact_mod_cast hsim
    exact hsimR.trans (mul_le_mul_of_nonneg_left (hcost_GR_pt rand) (by positivity))
  have hexp_Base := expectedCost_le _ (baseRingBBOracle A) (baseRingBBWeight L) _ hcost_Base_pt
  exact ⟨f, hf, hirr, hdeg, hfp_GR, hexp_GR, hfp_Base, hexp_Base⟩

/-- Unconditional classical-multiplication (`ω = 3`, `τ(3) = 5 / 2`) specialization of Theorem 7.3
(`main.tex:176, 1444-1445`), requiring NO abstract `HasUniformMatMulBound` hypothesis: computes
the Smith multiplicities of any `A ∈ (ℤ/p²ℤ)^{n × n}` with error `≤ ε` in `softO(n^{5/2})`
operations over both `GR(p^2, d)` and `ℤ/p²ℤ`. -/
theorem main_snf_complexity_cubic {p n : ℕ} [Fact p.Prime]
    {L_factor ε : ℝ} (hLf : 1 ≤ L_factor) (hn : 1 ≤ n) (hε : 0 < ε)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) (L : ℕ)
    (hL : (L : ℝ) ≤ L_factor * (n : ℝ)) :
    let d := Nat.log p (Nat.ceil ((snfFailNum n : ℝ) / ε)) + 1
    ∃ (f : ℤ[X]) (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))),
      f.natDegree = d ∧
      have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      have : Finite (ResField p f) := finite_resField p f hf
      let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
      let algBase := fun rand : SnfAlgRand 3 n (ResField p f) =>
        compileGaloisRingToBase hf
          (snfModP2M hf ((hasUniformMatMulBound_three p).2 f hf hirr) (by norm_num) hn rand)
      failProb (fun rand =>
        let out := (algBase rand).eval (baseRingBBOracle A)
        HasSNFMultiplicities p A out.1 out.2.1 out.2.2) ≤ ε ∧
      expectedCost algBase (baseRingBBOracle A) (baseRingBBWeight L) ≤
        (galoisRingSimFactor p d : ℝ) *
          (7680000 * L_factor * 3 * snfPolylog n * (5 + 4 + 2) * (n : ℝ) ^ ((5 : ℝ) / 2)) := by
  obtain ⟨f, hf, hirr, hdeg, _, _, hfp, hexp⟩ :=
    main_snf_complexity (hasUniformMatMulBound_three p) (by norm_num) (by norm_num) hLf hn hε A L hL
  refine ⟨f, hf, hirr, hdeg, hfp, ?_⟩
  have hmc : mainSnfWorkingCost 3 3 L_factor n =
      7680000 * L_factor * 3 * snfPolylog n * (5 + 4 + 2) * (n : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [mainSnfWorkingCost_eq, snfExponent_three]
    have h22 : (2 : ℝ) ^ ((3 : ℝ) - 1) = 4 := by norm_num
    have h21 : (2 : ℝ) ^ ((3 : ℝ) - 2) = 2 := by norm_num
    rw [h22, h21]
  rwa [← hmc]

/-! ### Non-degenerate intended-domain joint-hypothesis witness -/

/-- Concrete intended-domain non-vacuity witness: over `ℤ/9ℤ` (`p = 3`, `n = 3`), the non-diagonal
matrix `A = [[1, 1, 0], [0, 3, 0], [0, 0, 0]]` has exact Smith normal form multiplicities
`(1, 1, 1)` (all three invariant factors `1, p, 0` nontrivial) and jointly inhabits every
hypothesis of `main_snf_complexity_cubic` with `ε = 1 / 4`, `L = 6`, `L_factor = 2`. -/
theorem nondegenerate_witness_snf_3x3 :
    let A : Matrix (Fin 3) (Fin 3) (ZMod (3 ^ 2)) :=
      !![(1 : ZMod 9), 1, 0; 0, 3, 0; 0, 0, 0]
    HasSNFMultiplicities 3 A 1 1 1 ∧
    ∃ (f : ℤ[X]) (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod 3)))),
      have : Fact (Irreducible (f.map (Int.castRingHom (ZMod 3)))) := ⟨hirr⟩
      have : Finite (ResField 3 f) := finite_resField 3 f hf
      let _ : Fintype (ResField 3 f) := Fintype.ofFinite (ResField 3 f)
      let algBase := fun rand : SnfAlgRand 3 3 (ResField 3 f) =>
        compileGaloisRingToBase hf
          (snfModP2M hf ((hasUniformMatMulBound_three 3).2 f hf hirr) (by norm_num) (by omega) rand)
      failProb (fun rand =>
        let out := (algBase rand).eval (baseRingBBOracle A)
        HasSNFMultiplicities 3 A out.1 out.2.1 out.2.2) ≤ 1 / 4 := by
  intro A
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsnf : HasSNFMultiplicities 3 A 1 1 1 := by
    let Vm : Matrix (Fin 3) (Fin 3) (ZMod (3 ^ 2)) := !![1, -1, 0; 0, 1, 0; 0, 0, 1]
    let Vinv : Matrix (Fin 3) (Fin 3) (ZMod (3 ^ 2)) := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
    have hV1 : Vm * Vinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have hV2 : Vinv * Vm = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    let V : Matrix.GeneralLinearGroup (Fin 3) (ZMod (3 ^ 2)) := ⟨Vm, Vinv, hV1, hV2⟩
    refine HasSNFMultiplicities.mk (by norm_num) 1 V ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, V, Vm, snfDiag_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
  obtain ⟨f, hf, hirr, _, hfp, _⟩ :=
    main_snf_complexity_cubic (p := 3) (n := 3) (L_factor := 2) (ε := 1 / 4)
      (by norm_num) (by omega) (by norm_num) A 6 (by norm_num)
  exact ⟨hsnf, f, hf, hirr, hfp⟩

end Papers.arxiv_2607_05800
