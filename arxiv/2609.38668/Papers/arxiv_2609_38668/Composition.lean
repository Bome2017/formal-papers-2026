module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38668.Security

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Chained Confidentiality Experiments and Byte-Framed Equivalence (`arXiv:2609.38668v1`)

Formalizes the adaptive pseudorandomness (`\eqref{eq:advpr}`) and IND-CPA (`\eqref{eq:advcpa}`)
experiments, the exact factor-of-2 bit-guessing equivalence, and the byte-framed `encMessage`
reduction of Andrea Rondelli, *"Z-Sigil: A Public-Key Cryptosystem with Chained Selection over a
Fiber Bundle of Module-Lattice Keys"* (`arXiv:2609.38668v1`). The hybrid reductions and Theorem 8.3
(`thm:composition`) follow in `CompositionReduction`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2609.38668»`.

* `StreamCT`, `prependBlocks`, `prependBlocks_apply`, `encPairAtPMF`, `encPairAtPMF_def`,
  `prRunReal`, `prRunReal_def`, `prRunIdeal`, `prRunIdeal_def`, `prRealExp`, `prIdealExp`,
  `prAdv`, `prAdv_nonneg`, `cpaExp`, `cpaAdv`, `cpaAdv_nonneg`, `cpaBitGuessExp`,
  `cpaBitGuessAdv`, `cpaBitGuessAdv_eq_half_cpaAdv`:
  two-stage adaptive pseudorandomness and IND-CPA experiments (`\eqref{eq:advpr}`,
  `\eqref{eq:advcpa}`, Section 8.1) and the exact factor-of-2 bit-guessing equivalence.
* `framedBlocks`, `framedBlocksOfLen`, `framedPrRealExp`, `framedPrIdealExp`, `framedPrAdv`,
  `framedCpaExp`, `framedCpaAdv`, `prependAndEncode_eq_prependBlocks_ofLen`,
  `framedPrRealExp_eq_prRealExp`, `framedPrAdv_eq_prAdv`, `framedCpaExp_eq_cpaExp`,
  `framedCpaAdv_eq_cpaAdv`:
  byte-framed `encMessage` security experiments with `uniformPMF` 32-byte leading blocks, shown
  distributionally identical to the bit-block experiments.

## Source correspondence

* Section 8.1 (`\eqref{eq:advpr}`, `\eqref{eq:advcpa}`, lines 762–767): all experiment
  definitions, bit-guessing equivalence, and byte-framed experiment equivalences.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2609_38668

/-- Finite instance on `UInt8` via `Fin 256` for uniform nonce sampling. -/
scoped instance instFintypeUInt8 : Fintype UInt8 :=
  Fintype.ofEquiv (Fin 256)
    ⟨UInt8.ofFin, UInt8.toFin, by intro x; simp, by intro x; simp⟩

/-! ### Internal PMF, product-splitting, and telescoping combinators -/

section InternalCombinators

private lemma pmf_bind_comm {α β γ : Type*} (P : PMF α) (Q : PMF β) (f : α → β → PMF γ) :
    (P.bind fun a ↦ Q.bind fun b ↦ f a b) = Q.bind fun b ↦ P.bind fun a ↦ f a b := by
  ext c
  simp only [PMF.bind_apply]
  have hmul : ∀ a, P a * (∑' b, Q b * f a b c) = ∑' b, P a * (Q b * f a b c) :=
    fun a ↦ ENNReal.tsum_mul_left.symm
  simp_rw [hmul]
  rw [tsum_comm]
  refine tsum_congr fun b ↦ (ENNReal.tsum_mul_left.symm.trans (tsum_congr fun a ↦ ?_)).symm
  rw [← mul_assoc, mul_comm (Q b) (P a), mul_assoc]

private lemma sum_fin_sub {M : ℕ} (f : ℕ → ℝ) :
    (∑ j : Fin M, (f j.val - f (j.val + 1))) = f 0 - f M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; ring

private lemma finPiPMF_zero_eq {α : Type*} (p : Fin 0 → PMF α) :
    finPiPMF p = PMF.pure finZeroElim := by
  ext f
  rw [finPiPMF_apply, Fin.prod_univ_zero, PMF.pure_apply, ite_eq_left (Subsingleton.elim _ _)]

private lemma finPiPMF_succ_eq {α : Type*} {m : ℕ} (p : Fin (m + 1) → PMF α) :
    finPiPMF p = (p 0).bind fun x ↦ (finPiPMF fun i ↦ p i.succ).map (Fin.cons x) := by
  classical
  ext f
  rw [finPiPMF_apply, Fin.prod_univ_succ, PMF.bind_apply]
  have hpt (x : α) : p 0 x * ((finPiPMF fun i ↦ p i.succ).map (Fin.cons x)) f =
      if x = f 0 then p 0 (f 0) * ∏ i : Fin m, p i.succ (f i.succ) else 0 := by
    rw [PMF.map_apply]
    split_ifs with hx
    · subst hx; congr 1
      refine (tsum_eq_single (Fin.tail f) fun g hg ↦ ?_).trans
        (by rw [finPiPMF_apply]; simp; rfl)
      simp [show f ≠ Fin.cons (f 0) g from fun h ↦
        hg (by ext i; simpa [Fin.tail] using (congrFun h i.succ).symm)]
    · refine mul_eq_zero_of_right _ ((tsum_congr fun a ↦ ?_).trans tsum_zero)
      simp [show f ≠ Fin.cons x a from fun h ↦ hx (by simpa using (congrFun h 0).symm)]
  simp_rw [hpt]
  rw [tsum_ite_eq]

private lemma finPiPMF_map {α β : Type*} :
    ∀ {m : ℕ} (p : Fin m → PMF α) (φ : Fin m → α → β),
      (finPiPMF p).map (fun x i ↦ φ i (x i)) = finPiPMF fun i ↦ (p i).map (φ i)
  | 0, p, φ => by
    rw [finPiPMF_zero_eq, finPiPMF_zero_eq, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i ↦ Fin.elim0 i)
  | m + 1, p, φ => by
    rw [finPiPMF_succ_eq p, finPiPMF_succ_eq (fun i ↦ (p i).map (φ i)),
      PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind (p 0)) (funext fun x ↦ ?_)
    have ih := finPiPMF_map (fun i ↦ p i.succ) (fun i ↦ φ i.succ)
    have hmap := congrArg (PMF.map (@Fin.cons m (fun _ ↦ β) (φ 0 x))) ih
    simp only [PMF.map_comp] at hmap ⊢
    refine Eq.trans ?_ hmap
    refine congrArg (fun f ↦ (finPiPMF fun i ↦ p i.succ).map f) (funext fun g ↦ ?_)
    exact funext (Fin.cases rfl fun _ ↦ rfl)

private lemma bind_finPiPMF_update_pure {α : Type*} {m : ℕ} (p : Fin m → PMF α) (j : Fin m)
    (Q : PMF α) :
    (Q.bind fun y ↦ finPiPMF (Function.update p j (PMF.pure y))) =
      finPiPMF (Function.update p j Q) := by
  classical
  ext b
  rw [PMF.bind_apply, finPiPMF_apply]
  have hterm : ∀ y : α, Q y * finPiPMF (Function.update p j (PMF.pure y)) b =
      if y = b j then Q (b j) * ∏ t ∈ Finset.univ.erase j, p t (b t) else 0 := fun y ↦ by
    rw [finPiPMF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self, PMF.pure_apply]
    have hrest : (∏ t ∈ Finset.univ.erase j, Function.update p j (PMF.pure y) t (b t)) =
        ∏ t ∈ Finset.univ.erase j, p t (b t) :=
      Finset.prod_congr rfl fun t ht ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
    rw [hrest]
    by_cases hy : b j = y
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  simp_rw [hterm, tsum_ite_eq]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun t ht ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

private lemma finPiPMF_map_eval {α : Type*} :
    ∀ {m : ℕ} (p : Fin m → PMF α) (j : Fin m), (finPiPMF p).map (· j) = p j
  | 0, _, j => Fin.elim0 j
  | m + 1, p, j => by
    rw [finPiPMF_succ_eq p]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [PMF.map_bind]
      have hconst : ∀ x : α,
          ((finPiPMF fun i ↦ p i.succ).map (@Fin.cons m (fun _ ↦ α) x)).map (fun f ↦ f 0) =
            PMF.pure x := fun x ↦ by
        rw [PMF.map_comp]
        have hfn : ((fun f : Fin (m + 1) → α ↦ f 0) ∘ @Fin.cons m (fun _ ↦ α) x) =
            Function.const (Fin m → α) x := funext fun _ ↦ rfl
        rw [hfn, PMF.map_const]
      simp_rw [hconst, PMF.bind_pure]
    · rw [PMF.map_bind]
      have hstep : ∀ x : α,
          ((finPiPMF fun i ↦ p i.succ).map (@Fin.cons m (fun _ ↦ α) x)).map
              (fun f ↦ f j'.succ) =
            (finPiPMF fun i ↦ p i.succ).map (· j') := fun x ↦ by
        rw [PMF.map_comp]
        exact congrArg (fun f ↦ (finPiPMF fun i ↦ p i.succ).map f) (funext fun _ ↦ rfl)
      simp_rw [hstep, finPiPMF_map_eval (fun i ↦ p i.succ) j', PMF.bind_const]

private lemma finPiPMF_update_coord_pair {α : Type*} :
    ∀ {m : ℕ} (p : Fin m → PMF α) (j : Fin m),
      ((p j).bind fun z ↦ (finPiPMF p).map fun b_all ↦ (Function.update b_all j z, z)) =
        (finPiPMF p).map fun b ↦ (b, b j)
  | 0, _, j => Fin.elim0 j
  | m + 1, p, j => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [finPiPMF_succ_eq p, PMF.map_bind]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine congrArg (PMF.bind (p 0)) (funext fun z ↦ ?_)
      have hleft : ∀ x : α,
          ((finPiPMF fun i ↦ p i.succ).map
            (fun y ↦ (Function.update (@Fin.cons m (fun _ ↦ α) x y) 0 z, z))) =
          (finPiPMF fun i ↦ p i.succ).map
            (fun y ↦ (@Fin.cons m (fun _ ↦ α) z y, z)) := fun x ↦ by
        refine congrArg (fun f ↦ (finPiPMF fun i ↦ p i.succ).map f) (funext fun y ↦ ?_)
        exact Prod.ext (funext (Fin.cases rfl fun _ ↦ rfl)) rfl
      simp_rw [hleft, PMF.bind_const]
      refine congrArg (fun f ↦ (finPiPMF fun i ↦ p i.succ).map f) (funext fun y ↦ ?_)
      rfl
    · rw [finPiPMF_succ_eq p, PMF.map_bind]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [pmf_bind_comm]
      refine congrArg (PMF.bind (p 0)) (funext fun x ↦ ?_)
      have ih := finPiPMF_update_coord_pair (fun i ↦ p i.succ) j'
      have hmap := congrArg (PMF.map fun q : (Fin m → α) × α ↦
        (@Fin.cons m (fun _ ↦ α) x q.1, q.2)) ih
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hmap
      refine Eq.trans ?_ hmap
      refine congrArg (PMF.bind (p j'.succ)) (funext fun z ↦ ?_)
      refine congrArg (fun f ↦ (finPiPMF fun i ↦ p i.succ).map f) (funext fun y ↦ ?_)
      refine Prod.ext (funext (Fin.cases ?_ fun i ↦ ?_)) rfl
      · simp [Function.update_of_ne (Fin.succ_ne_zero j').symm]
      · by_cases hi : i = j'
        · subst hi; simp
        · simp [hi, Fin.succ_inj]

private lemma pmf_bind_map_prod_apply {α β : Type*} (P : PMF α) (Q : PMF β) (a : α) (b : β) :
    (P.bind fun x ↦ Q.map fun y ↦ (x, y)) (a, b) = P a * Q b := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'; simp [hb'.symm]
  · intro a' ha'
    rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ ((tsum_congr fun b' ↦ ?_).trans tsum_zero)
    simp [show (a, b) ≠ (a', b') from fun h ↦ ha' (Prod.ext_iff.mp h).1.symm]

private lemma finPiPMF_add_split {α : Type*} {k T : ℕ} (p : Fin (k + T) → PMF α) :
    (finPiPMF p).map (fun h ↦
        (fun a : Fin k ↦ h (Fin.castAdd T a), fun t : Fin T ↦ h (Fin.natAdd k t))) =
      (finPiPMF fun a : Fin k ↦ p (Fin.castAdd T a)).bind fun x ↦
        (finPiPMF fun t : Fin T ↦ p (Fin.natAdd k t)).map fun y ↦ (x, y) := by
  classical
  let e : (Fin (k + T) → α) ≃ (Fin k → α) × (Fin T → α) :=
    { toFun := fun h ↦ (fun a ↦ h (Fin.castAdd T a), fun t ↦ h (Fin.natAdd k t))
      invFun := fun xy ↦ Fin.append xy.1 xy.2
      left_inv := fun h ↦ funext fun i ↦
        Fin.addCases (fun a ↦ by simp) (fun t ↦ by simp) i
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext (funext fun a ↦ by simp) (funext fun t ↦ by simp) }
  change (finPiPMF p).map e = _
  ext ⟨x, y⟩
  rw [PMF.map_apply, tsum_eq_single (e.symm (x, y)),
    ite_eq_left (e.apply_symm_apply (x, y)).symm,
    pmf_bind_map_prod_apply, finPiPMF_apply, finPiPMF_apply, finPiPMF_apply, Fin.prod_univ_add]
  · congr 1
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      change p (Fin.castAdd T a) (Fin.append x y (Fin.castAdd T a)) = _
      simp
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      change p (Fin.natAdd k t) (Fin.append x y (Fin.natAdd k t)) = _
      simp
  · intro h hh
    simp [show (x, y) ≠ e h from fun heq ↦ hh (by rw [heq]; simp)]

private lemma finPiPMF_succ_split {α : Type*} {k : ℕ} (p : Fin (k + 1) → PMF α) :
    (finPiPMF p).map (fun h ↦ (fun a : Fin k ↦ h a.castSucc, h (Fin.last k))) =
      (finPiPMF fun a : Fin k ↦ p a.castSucc).bind fun x ↦
        (p (Fin.last k)).map fun y ↦ (x, y) := by
  classical
  let e : (Fin (k + 1) → α) ≃ (Fin k → α) × α :=
    { toFun := fun h ↦ (fun a ↦ h a.castSucc, h (Fin.last k))
      invFun := fun xy ↦ @Fin.snoc k (fun _ ↦ α) xy.1 xy.2
      left_inv := fun h ↦ Fin.snoc_init_self h
      right_inv := fun ⟨x, y⟩ ↦ by simp }
  change (finPiPMF p).map e = _
  ext ⟨x, y⟩
  rw [PMF.map_apply, tsum_eq_single (e.symm (x, y)),
    ite_eq_left (e.apply_symm_apply (x, y)).symm,
    pmf_bind_map_prod_apply, finPiPMF_apply, finPiPMF_apply, Fin.prod_univ_castSucc]
  · congr 1
    · refine Finset.prod_congr rfl fun a _ ↦ ?_
      change p a.castSucc (@Fin.snoc k (fun _ ↦ α) x y a.castSucc) = _
      simp
    · change p (Fin.last k) (@Fin.snoc k (fun _ ↦ α) x y (Fin.last k)) = _
      simp
  · intro h hh
    simp [show (x, y) ≠ e h from fun heq ↦ hh (by rw [heq]; simp)]

private lemma uniformPMF_map_addRight {α : Type*} [Fintype α] [Nonempty α] [AddCommGroup α]
    (c : α) : (uniformPMF α).map (· + c) = uniformPMF α :=
  uniformPMF_map_equiv (Equiv.addRight c)

end InternalCombinators

/-! ### Section 8.1: Pseudorandomness, IND-CPA, and bit-guessing experiments -/

section SecurityExperiments

/-- Stream ciphertext `(iv, ((u_i, v_i))_{i < L})` carrying the 32-byte nonce `iv` and `L` pairs
in `R_q^k × R_q` (Section 8.1). -/
abbrev StreamCT (q n k L : ℕ) : Type :=
  (Fin 32 → UInt8) × (Fin L → (Fin k → NegacyclicRing q n) × NegacyclicRing q n)

/-- Prepend `ν` leading bit-blocks `pad` to `ℓ` payload bit-blocks `m` (Section 5.3 / 8.1). -/
def prependBlocks {ν ℓ n : ℕ} (pad : Fin ν → Fin n → Bool) (m : Fin ℓ → Fin n → Bool) :
    Fin (ν + ℓ) → Fin n → Bool :=
  fun i ↦ if hi : i.val < ν then pad ⟨i.val, hi⟩ else m ⟨i.val - ν, by omega⟩

/-- Pointwise evaluation of `prependBlocks`. -/
@[simp] theorem prependBlocks_apply {ν ℓ n : ℕ} (pad : Fin ν → Fin n → Bool)
    (m : Fin ℓ → Fin n → Bool) (i : Fin (ν + ℓ)) :
    prependBlocks pad m i =
      if hi : i.val < ν then pad ⟨i.val, hi⟩ else m ⟨i.val - ν, by omega⟩ := by rfl

/-- Single-block honest ciphertext-pair distribution `(u_p, v_p)` at position `p : Fin L` given
public key `pk`, nonce `iv`, and full stream `full` (Section 5.2 / 8.1). -/
def encPairAtPMF (q n k T η : ℕ) [NeZero n] {State : Type*}
    (H : DomainHash State n T) (iv : Fin 32 → UInt8) (pk : PublicKey q n k T)
    {L : ℕ} (full : Fin L → Fin n → Bool) (p : Fin L) :
    PMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n) :=
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  (encBlockCoinsPMF n k η hn).map fun coins ↦
    encBlockAt hn H (chainState H iv full p.val) pk.1 pk.2
      (redModqVec q n coins.1) (redModqVec q n coins.2.1) (redModq q n coins.2.2) (full p)

/-- Definitional expansion of `encPairAtPMF`. -/
theorem encPairAtPMF_def (q n k T η : ℕ) [NeZero n] {State : Type*}
    (H : DomainHash State n T) (iv : Fin 32 → UInt8) (pk : PublicKey q n k T)
    {L : ℕ} (full : Fin L → Fin n → Bool) (p : Fin L) :
    encPairAtPMF q n k T η H iv pk full p =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      (encBlockCoinsPMF n k η hn).map fun coins ↦
        encBlockAt hn H (chainState H iv full p.val) pk.1 pk.2
          (redModqVec q n coins.1) (redModqVec q n coins.2.1) (redModq q n coins.2.2)
          (full p) := by rfl

private lemma finPiPMF_encBlockCoins_map_encStream (q n k T η : ℕ) [NeZero n]
    {State : Type*} (H : DomainHash State n T) (iv : Fin 32 → UInt8) (pk : PublicKey q n k T)
    {L : ℕ} (full : Fin L → Fin n → Bool) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    (finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn).map
        (fun coins ↦ encStream hn H iv pk.1 pk.2
          (fun p ↦ redModqVec q n (coins p).1)
          (fun p ↦ redModqVec q n (coins p).2.1)
          (fun p ↦ redModq q n (coins p).2.2) full) =
      finPiPMF (encPairAtPMF q n k T η H iv pk full) := by
  intro hn
  have hfun : encPairAtPMF q n k T η H iv pk full = fun p ↦
      (encBlockCoinsPMF n k η hn).map fun coins ↦
        encBlockAt hn H (chainState H iv full p.val) pk.1 pk.2
          (redModqVec q n coins.1) (redModqVec q n coins.2.1) (redModq q n coins.2.2)
          (full p) := funext fun p ↦ encPairAtPMF_def q n k T η H iv pk full p
  let Coins := (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) ×
    NegacyclicIntRing n
  have hstream : (fun (coins : Fin L → Coins) ↦ encStream hn H iv pk.1 pk.2
      (fun p ↦ redModqVec q n (coins p).1)
      (fun p ↦ redModqVec q n (coins p).2.1)
      (fun p ↦ redModq q n (coins p).2.2) full) =
      fun (coins : Fin L → Coins) (p : Fin L) ↦
        encBlockAt hn H (chainState H iv full p.val) pk.1 pk.2
          (redModqVec q n (coins p).1) (redModqVec q n (coins p).2.1)
          (redModq q n (coins p).2.2) (full p) :=
    funext fun coins ↦ funext fun p ↦ encStream_apply hn H iv pk.1 pk.2 _ _ _ full p
  rw [hfun, hstream]
  exact finPiPMF_map (fun _ : Fin L ↦ encBlockCoinsPMF n k η hn)
    (fun (p : Fin L) (c : Coins) ↦ encBlockAt hn H (chainState H iv full p.val) pk.1 pk.2
      (redModqVec q n c.1) (redModqVec q n c.2.1) (redModq q n c.2.2) (full p))

/-- Real pseudorandomness challenger execution given public key `pk` (Section 8.1). -/
def prRunReal (q n k T η ν ℓ : ℕ) [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (pk : PublicKey q n k T) : PMF Bool :=
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  (A₁ pk).bind fun (m, st) ↦
    (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
      (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
        (finPiPMF fun _ : Fin (ν + ℓ) ↦ encBlockCoinsPMF n k η hn).bind fun coins ↦
          let ct := encStream hn H iv pk.1 pk.2
            (fun p ↦ redModqVec q n (coins p).1)
            (fun p ↦ redModqVec q n (coins p).2.1)
            (fun p ↦ redModq q n (coins p).2.2)
            (prependBlocks pad m)
          A₂ (st, iv, ct)

/-- Definitional expansion of `prRunReal`. -/
theorem prRunReal_def (q n k T η ν ℓ : ℕ) [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (pk : PublicKey q n k T) :
    prRunReal q n k T η ν ℓ H A₁ A₂ pk =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      (A₁ pk).bind fun (m, st) ↦
        (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
          (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
            (finPiPMF fun _ : Fin (ν + ℓ) ↦ encBlockCoinsPMF n k η hn).bind fun coins ↦
              let ct := encStream hn H iv pk.1 pk.2
                (fun p ↦ redModqVec q n (coins p).1)
                (fun p ↦ redModqVec q n (coins p).2.1)
                (fun p ↦ redModq q n (coins p).2.2)
                (prependBlocks pad m)
              A₂ (st, iv, ct) := by rfl

/-- Ideal pseudorandomness challenger execution given public key `pk` (Section 8.1). -/
def prRunIdeal (q n k T ν ℓ : ℕ) [NeZero q] [NeZero n] {St : Type*}
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (pk : PublicKey q n k T) : PMF Bool :=
  (A₁ pk).bind fun (_, st) ↦
    (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
      (finPiPMF fun _ : Fin (ν + ℓ) ↦
        uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)).bind fun pairs ↦
          A₂ (st, iv, pairs)

/-- Definitional expansion of `prRunIdeal`. -/
theorem prRunIdeal_def (q n k T ν ℓ : ℕ) [NeZero q] [NeZero n] {St : Type*}
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (pk : PublicKey q n k T) :
    prRunIdeal q n k T ν ℓ A₁ A₂ pk =
      (A₁ pk).bind fun (_, st) ↦
        (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
          (finPiPMF fun _ : Fin (ν + ℓ) ↦
            uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)).bind fun pairs ↦
              A₂ (st, iv, pairs) := by rfl

/-- Real pseudorandomness experiment (`\eqref{eq:advpr}`, Section 8.1). -/
def prRealExp (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) : PMF Bool :=
  (pkRealPMF q n k T η).bind (prRunReal q n k T η ν ℓ H A₁ A₂)

/-- Ideal pseudorandomness experiment keeping honest `pk` (`\eqref{eq:advpr}`, Section 8.1). -/
def prIdealExp (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {St : Type*}
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) : PMF Bool :=
  (pkRealPMF q n k T η).bind (prRunIdeal q n k T ν ℓ A₁ A₂)

/-- Definitional expansion of `prRealExp`. -/
theorem prRealExp_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) :
    prRealExp q n k T η ν ℓ H A₁ A₂ =
      (pkRealPMF q n k T η).bind (prRunReal q n k T η ν ℓ H A₁ A₂) := by rfl

/-- Definitional expansion of `prIdealExp`. -/
theorem prIdealExp_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {St : Type*}
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) :
    prIdealExp q n k T η ν ℓ A₁ A₂ =
      (pkRealPMF q n k T η).bind (prRunIdeal q n k T ν ℓ A₁ A₂) := by rfl

/-- Pseudorandomness advantage `Adv^{pr} = |Pr[Real = true] - Pr[Ideal = true]|`
(`\eqref{eq:advpr}`, Section 8.1). -/
def prAdv (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) : ℝ :=
  |pmfAcceptProb (prRealExp q n k T η ν ℓ H A₁ A₂) -
    pmfAcceptProb (prIdealExp q n k T η ν ℓ A₁ A₂)|

/-- Definitional expansion of `prAdv`. -/
theorem prAdv_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) :
    prAdv q n k T η ν ℓ H A₁ A₂ =
      |pmfAcceptProb (prRealExp q n k T η ν ℓ H A₁ A₂) -
        pmfAcceptProb (prIdealExp q n k T η ν ℓ A₁ A₂)| := by rfl

/-- `prAdv` is nonnegative. -/
theorem prAdv_nonneg (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) :
    0 ≤ prAdv q n k T η ν ℓ H A₁ A₂ := abs_nonneg _

/-- IND-CPA experiment encrypting `m₀` (`b = false`) or `m₁` (`b = true`) (`\eqref{eq:advcpa}`,
Section 8.1). -/
def cpaExp (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T →
      PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (b : Bool) : PMF Bool :=
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  (pkRealPMF q n k T η).bind fun pk ↦
    (A₁ pk).bind fun (m₀, m₁, st) ↦
      (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
        (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
          (finPiPMF fun _ : Fin (ν + ℓ) ↦ encBlockCoinsPMF n k η hn).bind fun coins ↦
            let ct := encStream hn H iv pk.1 pk.2
              (fun p ↦ redModqVec q n (coins p).1)
              (fun p ↦ redModqVec q n (coins p).2.1)
              (fun p ↦ redModq q n (coins p).2.2)
              (prependBlocks pad (if b then m₁ else m₀))
            A₂ (st, iv, ct)

/-- Definitional expansion of `cpaExp`. -/
theorem cpaExp_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T →
      PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (b : Bool) :
    cpaExp q n k T η ν ℓ H A₁ A₂ b =
      let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
      (pkRealPMF q n k T η).bind fun pk ↦
        (A₁ pk).bind fun (m₀, m₁, st) ↦
          (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
            (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
              (finPiPMF fun _ : Fin (ν + ℓ) ↦ encBlockCoinsPMF n k η hn).bind fun coins ↦
                let ct := encStream hn H iv pk.1 pk.2
                  (fun p ↦ redModqVec q n (coins p).1)
                  (fun p ↦ redModqVec q n (coins p).2.1)
                  (fun p ↦ redModq q n (coins p).2.2)
                  (prependBlocks pad (if b then m₁ else m₀))
                A₂ (st, iv, ct) := by rfl

/-- IND-CPA advantage `Adv^{cpa} = |Pr[Exp(0) = true] - Pr[Exp(1) = true]|`
(`\eqref{eq:advcpa}`, Section 8.1). -/
def cpaAdv (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T →
      PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) : ℝ :=
  |pmfAcceptProb (cpaExp q n k T η ν ℓ H A₁ A₂ false) -
    pmfAcceptProb (cpaExp q n k T η ν ℓ H A₁ A₂ true)|

/-- Definitional expansion of `cpaAdv`. -/
theorem cpaAdv_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T →
      PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) :
    cpaAdv q n k T η ν ℓ H A₁ A₂ =
      |pmfAcceptProb (cpaExp q n k T η ν ℓ H A₁ A₂ false) -
        pmfAcceptProb (cpaExp q n k T η ν ℓ H A₁ A₂ true)| := by rfl

/-- `cpaAdv` is nonnegative. -/
theorem cpaAdv_nonneg (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T →
      PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) :
    0 ≤ cpaAdv q n k T η ν ℓ H A₁ A₂ := abs_nonneg _

/-- Bit-guessing IND-CPA experiment returning `true` when `A₂` predicts uniform challenge bit `b`
(Section 8.1, line 765). -/
def cpaBitGuessExp (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T →
      PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) : PMF Bool :=
  (uniformPMF Bool).bind fun b ↦ (cpaExp q n k T η ν ℓ H A₁ A₂ b).map fun b' ↦ decide (b' = b)

/-- Bit-guessing IND-CPA advantage `|Pr[A₂(Enc(m_b)) = b] - 1 / 2|` (Section 8.1, line 765). -/
def cpaBitGuessAdv (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T)
    (A₁ : PublicKey q n k T →
      PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) : ℝ :=
  |pmfAcceptProb (cpaBitGuessExp q n k T η ν ℓ H A₁ A₂) - 1 / 2|

/-- Exact bit-guessing equivalence `|Pr[A₂(Enc(m_b)) = b] - 1 / 2| = Adv^{cpa} / 2`
(Section 8.1, line 765). -/
theorem cpaBitGuessAdv_eq_half_cpaAdv (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T →
      PMF ((Fin ℓ → Fin n → Bool) × (Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) :
    cpaBitGuessAdv q n k T η ν ℓ H A₁ A₂ = cpaAdv q n k T η ν ℓ H A₁ A₂ / 2 := by
  have hfalse : ∀ P : PMF Bool,
      pmfAcceptProb (P.map fun b' ↦ decide (b' = false)) = 1 - pmfAcceptProb P := fun P ↦ by
    rw [pmfAcceptProb_def, pmfAcceptProb_def, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    have h1 : P true + P false = 1 := by
      simpa [tsum_fintype, Fintype.sum_bool] using PMF.tsum_coe P
    have htot : (P true).toReal + (P false).toReal = 1 := by
      rw [← ENNReal.toReal_add (PMF.apply_ne_top P true) (PMF.apply_ne_top P false), h1,
        ENNReal.toReal_one]
    simp
    linarith
  have htrue : ∀ P : PMF Bool,
      pmfAcceptProb (P.map fun b' ↦ decide (b' = true)) = pmfAcceptProb P := fun P ↦ by
    rw [pmfAcceptProb_def, pmfAcceptProb_def, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp
  rw [cpaBitGuessAdv, cpaBitGuessExp, pmfAcceptProb_uniformPMF_bind, Fintype.card_bool,
    Fintype.sum_bool, hfalse, htrue, cpaAdv_def]
  norm_num
  have hhalf : (1 / 2 : ℝ) * (pmfAcceptProb (cpaExp q n k T η ν ℓ H A₁ A₂ true) +
      (1 - pmfAcceptProb (cpaExp q n k T η ν ℓ H A₁ A₂ false))) - 1 / 2 =
      -(pmfAcceptProb (cpaExp q n k T η ν ℓ H A₁ A₂ false) -
        pmfAcceptProb (cpaExp q n k T η ν ℓ H A₁ A₂ true)) / 2 := by ring
  rw [hhalf, abs_div, abs_neg]
  simp only [abs_of_pos (two_pos : (0 : ℝ) < 2)]

/-! ### Byte-framed message equivalence (`n = 256`, `encMessage`) -/

/-- Bit blocks extracted from `frameBytes msg` (`n = defaultN = 256`). -/
def framedBlocks (msg : List UInt8) : Fin (framedBlockCount msg.length) → Fin defaultN → Bool :=
  fun i ↦ bytes32ToBits ((frameBytes msg)[i.val]'(by rw [length_frameBytes]; exact i.isLt))

private def pad32BitEquiv (ν : ℕ) :
    (Fin ν → Fin 32 → UInt8) ≃ (Fin ν → Fin defaultN → Bool) :=
  Equiv.piCongrRight fun _ ↦
    { toFun := bytes32ToBits
      invFun := bitsToBytes32
      left_inv := bitsToBytes32_bytes32ToBits
      right_inv := bytes32ToBits_bitsToBytes32 }

private lemma uniformPMF_pad32_map_bits (ν : ℕ) :
    (uniformPMF (Fin ν → Fin 32 → UInt8)).map (fun pad i ↦ bytes32ToBits (pad i)) =
      uniformPMF (Fin ν → Fin defaultN → Bool) :=
  uniformPMF_map_equiv (pad32BitEquiv ν)

/-- Coerce a byte-framed message `msg` with `framedBlockCount msg.length = ℓ` to a `Fin ℓ` block
stream. -/
def framedBlocksOfLen {ℓ : ℕ} (msg : { m : List UInt8 // framedBlockCount m.length = ℓ }) :
    Fin ℓ → Fin defaultN → Bool :=
  fun i ↦ framedBlocks msg.1 (Fin.cast msg.2.symm i)

/-- Byte-framed real pseudorandomness experiment using `encMessage` with `uniformPMF` 32-byte
leading padding blocks (`n = defaultN = 256`, Section 8.1). -/
def framedPrRealExp (q k T η ν ℓ : ℕ) [NeZero q] {State St : Type*}
    (H : DomainHash State defaultN T)
    (A₁ : PublicKey q defaultN k T →
      PMF ({ m : List UInt8 // framedBlockCount m.length = ℓ } × St))
    (A₂ : St × StreamCT q defaultN k (ν + ℓ) → PMF Bool) : PMF Bool :=
  (pkRealPMF q defaultN k T η).bind fun pk ↦
    (A₁ pk).bind fun (msg, st) ↦
      (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
        (uniformPMF (Fin ν → Fin 32 → UInt8)).bind fun pad ↦
          (finPiPMF fun _ : Fin (ν + ℓ) ↦ encBlockCoinsPMF defaultN k η (by decide)).bind
            fun coins ↦
              let ct := encStream (by decide) H iv pk.1 pk.2
                (fun p ↦ redModqVec q defaultN (coins p).1)
                (fun p ↦ redModqVec q defaultN (coins p).2.1)
                (fun p ↦ redModq q defaultN (coins p).2.2)
                (prependBlocks (fun i ↦ bytes32ToBits (pad i)) (framedBlocksOfLen msg))
              A₂ (st, iv, ct)

/-- Byte-framed ideal pseudorandomness experiment (`n = defaultN = 256`, Section 8.1). -/
def framedPrIdealExp (q k T η ν ℓ : ℕ) [NeZero q] {St : Type*}
    (A₁ : PublicKey q defaultN k T →
      PMF ({ m : List UInt8 // framedBlockCount m.length = ℓ } × St))
    (A₂ : St × StreamCT q defaultN k (ν + ℓ) → PMF Bool) : PMF Bool :=
  prIdealExp q defaultN k T η ν ℓ
    (fun pk ↦ (A₁ pk).map fun (msg, st) ↦ (framedBlocksOfLen msg, st)) A₂

/-- Byte-framed pseudorandomness advantage (`n = defaultN = 256`, Section 8.1). -/
def framedPrAdv (q k T η ν ℓ : ℕ) [NeZero q] {State St : Type*}
    (H : DomainHash State defaultN T)
    (A₁ : PublicKey q defaultN k T →
      PMF ({ m : List UInt8 // framedBlockCount m.length = ℓ } × St))
    (A₂ : St × StreamCT q defaultN k (ν + ℓ) → PMF Bool) : ℝ :=
  |pmfAcceptProb (framedPrRealExp q k T η ν ℓ H A₁ A₂) -
    pmfAcceptProb (framedPrIdealExp q k T η ν ℓ A₁ A₂)|

/-- Byte-framed IND-CPA experiment (`n = defaultN = 256`, Section 8.1). -/
def framedCpaExp (q k T η ν ℓ : ℕ) [NeZero q] {State St : Type*}
    (H : DomainHash State defaultN T)
    (A₁ : PublicKey q defaultN k T →
      PMF ({ m : List UInt8 // framedBlockCount m.length = ℓ } ×
        { m : List UInt8 // framedBlockCount m.length = ℓ } × St))
    (A₂ : St × StreamCT q defaultN k (ν + ℓ) → PMF Bool) (b : Bool) : PMF Bool :=
  (pkRealPMF q defaultN k T η).bind fun pk ↦
    (A₁ pk).bind fun (msg₀, msg₁, st) ↦
      (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
        (uniformPMF (Fin ν → Fin 32 → UInt8)).bind fun pad ↦
          (finPiPMF fun _ : Fin (ν + ℓ) ↦ encBlockCoinsPMF defaultN k η (by decide)).bind
            fun coins ↦
              let ct := encStream (by decide) H iv pk.1 pk.2
                (fun p ↦ redModqVec q defaultN (coins p).1)
                (fun p ↦ redModqVec q defaultN (coins p).2.1)
                (fun p ↦ redModq q defaultN (coins p).2.2)
                (prependBlocks (fun i ↦ bytes32ToBits (pad i))
                  (framedBlocksOfLen (if b then msg₁ else msg₀)))
              A₂ (st, iv, ct)

/-- Byte-framed IND-CPA advantage (`n = defaultN = 256`, Section 8.1). -/
def framedCpaAdv (q k T η ν ℓ : ℕ) [NeZero q] {State St : Type*}
    (H : DomainHash State defaultN T)
    (A₁ : PublicKey q defaultN k T →
      PMF ({ m : List UInt8 // framedBlockCount m.length = ℓ } ×
        { m : List UInt8 // framedBlockCount m.length = ℓ } × St))
    (A₂ : St × StreamCT q defaultN k (ν + ℓ) → PMF Bool) : ℝ :=
  |pmfAcceptProb (framedCpaExp q k T η ν ℓ H A₁ A₂ false) -
    pmfAcceptProb (framedCpaExp q k T η ν ℓ H A₁ A₂ true)|

/-- Equivalence showing `encMessage` (modulo length cast `msg.2`) matches `encStream` on
`prependBlocks` of `bytes32ToBits ∘ pad` and `framedBlocksOfLen msg`. -/
theorem prependAndEncode_eq_prependBlocks_ofLen {ν ℓ : ℕ} (pad : Fin ν → Fin 32 → UInt8)
    (msg : { m : List UInt8 // framedBlockCount m.length = ℓ }) (i : Fin (ν + ℓ)) :
    prependAndEncode pad msg.1 (Fin.cast (congrArg (ν + ·) msg.2.symm) i) =
      prependBlocks (fun j ↦ bytes32ToBits (pad j)) (framedBlocksOfLen msg) i := by
  simp only [prependAndEncode_apply, prependBlocks, framedBlocksOfLen, framedBlocks, Fin.val_cast]
  split_ifs <;> rfl

/-- Byte-framed real PR experiment equals `prRealExp` on the pushed-forward bit-block adversary. -/
theorem framedPrRealExp_eq_prRealExp (q k T η ν ℓ : ℕ) [NeZero q] {State St : Type*}
    (H : DomainHash State defaultN T)
    (A₁ : PublicKey q defaultN k T →
      PMF ({ m : List UInt8 // framedBlockCount m.length = ℓ } × St))
    (A₂ : St × StreamCT q defaultN k (ν + ℓ) → PMF Bool) :
    framedPrRealExp q k T η ν ℓ H A₁ A₂ =
      prRealExp q defaultN k T η ν ℓ H
        (fun pk ↦ (A₁ pk).map fun (msg, st) ↦ (framedBlocksOfLen msg, st)) A₂ := by
  rw [framedPrRealExp, prRealExp_def]
  refine congrArg (PMF.bind _) (funext fun pk ↦ ?_)
  rw [prRunReal_def, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨msg, st⟩ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun iv ↦ ?_)
  rw [← uniformPMF_pad32_map_bits ν, PMF.bind_map]
  rfl

/-- Byte-framed PR advantage equals `prAdv` on the pushed-forward bit-block adversary. -/
theorem framedPrAdv_eq_prAdv (q k T η ν ℓ : ℕ) [NeZero q] {State St : Type*}
    (H : DomainHash State defaultN T)
    (A₁ : PublicKey q defaultN k T →
      PMF ({ m : List UInt8 // framedBlockCount m.length = ℓ } × St))
    (A₂ : St × StreamCT q defaultN k (ν + ℓ) → PMF Bool) :
    framedPrAdv q k T η ν ℓ H A₁ A₂ =
      prAdv q defaultN k T η ν ℓ H
        (fun pk ↦ (A₁ pk).map fun (msg, st) ↦ (framedBlocksOfLen msg, st)) A₂ := by
  rw [framedPrAdv, prAdv_def, framedPrRealExp_eq_prRealExp]; rfl

/-- Byte-framed IND-CPA experiment equals `cpaExp` on the pushed-forward bit-block adversary. -/
theorem framedCpaExp_eq_cpaExp (q k T η ν ℓ : ℕ) [NeZero q] {State St : Type*}
    (H : DomainHash State defaultN T)
    (A₁ : PublicKey q defaultN k T →
      PMF ({ m : List UInt8 // framedBlockCount m.length = ℓ } ×
        { m : List UInt8 // framedBlockCount m.length = ℓ } × St))
    (A₂ : St × StreamCT q defaultN k (ν + ℓ) → PMF Bool) (b : Bool) :
    framedCpaExp q k T η ν ℓ H A₁ A₂ b =
      cpaExp q defaultN k T η ν ℓ H
        (fun pk ↦ (A₁ pk).map fun (m₀, m₁, st) ↦
          (framedBlocksOfLen m₀, framedBlocksOfLen m₁, st)) A₂ b := by
  rw [framedCpaExp, cpaExp_def]
  refine congrArg (PMF.bind _) (funext fun pk ↦ ?_)
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨m₀, m₁, st⟩ ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun iv ↦ ?_)
  rw [← uniformPMF_pad32_map_bits ν, PMF.bind_map]
  cases b <;> rfl

/-- Byte-framed IND-CPA advantage equals `cpaAdv` on the pushed-forward bit-block adversary. -/
theorem framedCpaAdv_eq_cpaAdv (q k T η ν ℓ : ℕ) [NeZero q] {State St : Type*}
    (H : DomainHash State defaultN T)
    (A₁ : PublicKey q defaultN k T →
      PMF ({ m : List UInt8 // framedBlockCount m.length = ℓ } ×
        { m : List UInt8 // framedBlockCount m.length = ℓ } × St))
    (A₂ : St × StreamCT q defaultN k (ν + ℓ) → PMF Bool) :
    framedCpaAdv q k T η ν ℓ H A₁ A₂ =
      cpaAdv q defaultN k T η ν ℓ H
        (fun pk ↦ (A₁ pk).map fun (m₀, m₁, st) ↦
          (framedBlocksOfLen m₀, framedBlocksOfLen m₁, st)) A₂ := by
  rw [framedCpaAdv, cpaAdv_def, framedCpaExp_eq_cpaExp, framedCpaExp_eq_cpaExp]

end SecurityExperiments

end Papers.arxiv_2609_38668
