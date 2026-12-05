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

public import Papers.arxiv_2609_38668.Composition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform-Key Ciphertext Hybrid Games (`arXiv:2609.38668v1`)

Formalizes the uniform-key ciphertext hybrid games `G_i` (`0 ≤ i ≤ ν + ℓ`) and the underlying
`PMF` / `finPiPMF` product-splitting combinators used in the proof of Theorem 8.3
(`\label{thm:composition}`, lines 777–793) of Andrea Rondelli, *"Z-Sigil: A Public-Key
Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys"*
(`arXiv:2609.38668v1`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2609.38668»`.

* `prHybridRun`, `prHybridRun_def`, `prHybridRun_zero`, `prHybridRun_last`,
  `prUniformHybridGame`, `prUniformHybridGame_def`, `prUniformHybridGame_zero`,
  `prUniformHybridGame_last`: uniform-key ciphertext hybrid games `G_i` (`0 ≤ i ≤ ν + ℓ`).
* `prHybridTail`, `prHybridTail_def`, `hybridBlockRun`, `hybridBlockRun_def`,
  `encBlockCoins_bind_prHybridTail`, `uniform_bind_prHybridTail`: single-pair ciphertext
  hybrid suffix and real/uniform single-step insertion lemmas.

## Source correspondence

* Section 8.1, Theorem 8.3 (`\label{thm:composition}`, lines 777–779): `prHybridRun`,
  `prUniformHybridGame`, `prHybridTail`, and single-block transition lemmas.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2609_38668

open scoped Papers.arxiv_2609_38668

/-! ### PMF and `finPiPMF` product-splitting combinators -/

section PmfCombinators

/-- Commute two independent `PMF.bind` draws. -/
theorem pmf_bind_comm {α β γ : Type*} (P : PMF α) (Q : PMF β) (f : α → β → PMF γ) :
    (P.bind fun a ↦ Q.bind fun b ↦ f a b) = Q.bind fun b ↦ P.bind fun a ↦ f a b := by
  ext c; simp only [PMF.bind_apply]
  have hmul : ∀ a, P a * (∑' b, Q b * f a b c) = ∑' b, P a * (Q b * f a b c) :=
    fun _ ↦ ENNReal.tsum_mul_left.symm
  simp_rw [hmul]; rw [tsum_comm]
  refine tsum_congr fun b ↦ (ENNReal.tsum_mul_left.symm.trans (tsum_congr fun a ↦ ?_)).symm
  rw [← mul_assoc, mul_comm (Q b) (P a), mul_assoc]

/-- Commute the third independent `PMF.bind` draw before the first two. -/
theorem pmf_bind_comm2 {α β γ δ : Type*} (P : PMF α) (Q : PMF β) (R : PMF γ)
    (F : α → β → γ → PMF δ) :
    (P.bind fun a ↦ Q.bind fun b ↦ R.bind fun c ↦ F a b c) =
      R.bind fun c ↦ P.bind fun a ↦ Q.bind fun b ↦ F a b c := by
  simp_rw [pmf_bind_comm Q R]; exact pmf_bind_comm P R _

/-- Commute the fourth independent `PMF.bind` draw before the first three. -/
theorem pmf_bind_comm3 {α β γ δ ε : Type*} (P : PMF α) (Q : PMF β) (R : PMF γ)
    (S : PMF δ) (F : α → β → γ → δ → PMF ε) :
    (P.bind fun a ↦ Q.bind fun b ↦ R.bind fun c ↦ S.bind fun d ↦ F a b c d) =
      S.bind fun d ↦ P.bind fun a ↦ Q.bind fun b ↦ R.bind fun c ↦ F a b c d := by
  simp_rw [pmf_bind_comm R S]; exact pmf_bind_comm2 P Q S _

/-- Commute one `PMF.bind` draw past three independent inner `PMF.bind` draws. -/
theorem pmf_bind_comm_three {α β₁ β₂ β₃ γ : Type*} (P : PMF α) (Q₁ : PMF β₁)
    (Q₂ : PMF β₂) (Q₃ : PMF β₃) (F : α → β₁ → β₂ → β₃ → PMF γ) :
    (P.bind fun a ↦ Q₁.bind fun b₁ ↦ Q₂.bind fun b₂ ↦ Q₃.bind fun b₃ ↦ F a b₁ b₂ b₃) =
      Q₁.bind fun b₁ ↦ Q₂.bind fun b₂ ↦ Q₃.bind fun b₃ ↦ P.bind fun a ↦ F a b₁ b₂ b₃ := by
  rw [pmf_bind_comm P Q₁]
  refine congrArg (PMF.bind Q₁) (funext fun _ ↦ ?_)
  rw [pmf_bind_comm P Q₂]
  exact congrArg (PMF.bind Q₂) (funext fun _ ↦ pmf_bind_comm P Q₃ _)

/-- Telescoping sum `∑ j < M, (f j - f (j + 1)) = f 0 - f M`. -/
theorem sum_fin_sub {M : ℕ} (f : ℕ → ℝ) :
    (∑ j : Fin M, (f j.val - f (j.val + 1))) = f 0 - f M := by
  induction M with
  | zero => simp
  | succ M ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith

private lemma finPiPMF_zero_eq {α : Type*} (p : Fin 0 → PMF α) :
    finPiPMF p = PMF.pure finZeroElim := by
  ext f
  rw [finPiPMF_apply, Fin.prod_univ_zero, PMF.pure_apply, ite_eq_left (Subsingleton.elim _ _)]

private lemma finPiPMF_succ_eq {α : Type*} {m : ℕ} (p : Fin (m + 1) → PMF α) :
    finPiPMF p = (p 0).bind fun x ↦ (finPiPMF fun i ↦ p i.succ).map (Fin.cons x) := by
  classical
  ext f; rw [finPiPMF_apply, Fin.prod_univ_succ, PMF.bind_apply]
  have hpt (x : α) : p 0 x * ((finPiPMF fun i ↦ p i.succ).map (Fin.cons x)) f =
      if x = f 0 then p 0 (f 0) * ∏ i : Fin m, p i.succ (f i.succ) else 0 := by
    rw [PMF.map_apply]; split_ifs with hx
    · subst hx; congr 1
      refine (tsum_eq_single (Fin.tail f) fun g hg ↦ ?_).trans (by rw [finPiPMF_apply]; simp; rfl)
      simp [show f ≠ Fin.cons (f 0) g from fun h ↦
        hg (by ext i; simpa [Fin.tail] using (congrFun h i.succ).symm)]
    · refine mul_eq_zero_of_right _ ((tsum_congr fun a ↦ ?_).trans tsum_zero)
      simp [show f ≠ Fin.cons x a from fun h ↦ hx (by simpa using (congrFun h 0).symm)]
  simp_rw [hpt, tsum_ite_eq]

private lemma finPiPMF_map {α β : Type*} :
    ∀ {m : ℕ} (p : Fin m → PMF α) (φ : Fin m → α → β),
      (finPiPMF p).map (fun x i ↦ φ i (x i)) = finPiPMF fun i ↦ (p i).map (φ i)
  | 0, p, φ => by
    rw [finPiPMF_zero_eq, finPiPMF_zero_eq, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i ↦ Fin.elim0 i)
  | m + 1, p, φ => by
    rw [finPiPMF_succ_eq p, finPiPMF_succ_eq (fun i ↦ (p i).map (φ i)), PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind (p 0)) (funext fun x ↦ ?_)
    have hmap := congrArg (PMF.map (@Fin.cons m (fun _ ↦ β) (φ 0 x)))
      (finPiPMF_map (fun i ↦ p i.succ) (fun i ↦ φ i.succ))
    simp only [PMF.map_comp] at hmap ⊢
    exact Eq.trans (congrArg (fun f ↦ (finPiPMF fun i ↦ p i.succ).map f)
      (funext fun _ ↦ funext (Fin.cases rfl fun _ ↦ rfl))) hmap

private lemma finPiPMF_encBlockCoins_map_encStream (q n k T η : ℕ) [NeZero n]
    {State : Type*} (H : DomainHash State n T) (iv : Fin 32 → UInt8) (pk : PublicKey q n k T)
    {L : ℕ} (full : Fin L → Fin n → Bool) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    (finPiPMF fun _ : Fin L ↦ encBlockCoinsPMF n k η hn).map
        (fun coins ↦ encStream hn H iv pk.1 pk.2 (fun p ↦ redModqVec q n (coins p).1)
          (fun p ↦ redModqVec q n (coins p).2.1) (fun p ↦ redModq q n (coins p).2.2) full) =
      finPiPMF (encPairAtPMF q n k T η H iv pk full) := by
  intro hn
  have hfun : encPairAtPMF q n k T η H iv pk full = fun p ↦
      (encBlockCoinsPMF n k η hn).map fun coins ↦
        encBlockAt hn H (chainState H iv full p.val) pk.1 pk.2 (redModqVec q n coins.1)
          (redModqVec q n coins.2.1) (redModq q n coins.2.2) (full p) :=
    funext fun p ↦ encPairAtPMF_def q n k T η H iv pk full p
  have hstream : (fun coins : Fin L → (Fin k → NegacyclicIntRing n) ×
      (Fin k → NegacyclicIntRing n) × NegacyclicIntRing n ↦
      encStream hn H iv pk.1 pk.2 (fun p ↦ redModqVec q n (coins p).1)
        (fun p ↦ redModqVec q n (coins p).2.1) (fun p ↦ redModq q n (coins p).2.2) full) =
      fun coins p ↦ encBlockAt hn H (chainState H iv full p.val) pk.1 pk.2
        (redModqVec q n (coins p).1) (redModqVec q n (coins p).2.1)
        (redModq q n (coins p).2.2) (full p) :=
    funext fun _ ↦ funext fun p ↦ encStream_apply hn H iv pk.1 pk.2 _ _ _ full p
  rw [hfun, hstream]
  exact finPiPMF_map (fun _ : Fin L ↦ encBlockCoinsPMF n k η hn)
    (fun (p : Fin L) (c : (Fin k → NegacyclicIntRing n) ×
      (Fin k → NegacyclicIntRing n) × NegacyclicIntRing n) ↦
      encBlockAt hn H (chainState H iv full p.val) pk.1 pk.2
        (redModqVec q n c.1) (redModqVec q n c.2.1) (redModq q n c.2.2) (full p))

/-- Sampling coordinate `j` from `Q` and the rest from `p` equals `finPiPMF` with `p j` replaced by
`Q`. -/
theorem bind_finPiPMF_update_pure {α : Type*} {m : ℕ} (p : Fin m → PMF α) (j : Fin m)
    (Q : PMF α) :
    (Q.bind fun y ↦ finPiPMF (Function.update p j (PMF.pure y))) =
      finPiPMF (Function.update p j Q) := by
  classical
  ext b; rw [PMF.bind_apply, finPiPMF_apply]
  have hterm : ∀ y : α, Q y * finPiPMF (Function.update p j (PMF.pure y)) b =
      if y = b j then Q (b j) * ∏ t ∈ Finset.univ.erase j, p t (b t) else 0 := fun y ↦ by
    rw [finPiPMF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self, PMF.pure_apply,
      Finset.prod_congr rfl fun t ht ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]]
    by_cases hy : b j = y <;> simp [hy, Ne.symm]
  simp_rw [hterm, tsum_ite_eq]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  exact congrArg (Q (b j) * ·) (Finset.prod_congr rfl fun t ht ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)])

/-- Congruence for `PMF.bind` over `finPiPMF` when coordinate `j` is fixed to `PMF.pure z`. -/
theorem finPiPMF_update_pure_bind_congr {α β : Type*} {m : ℕ} (p : Fin m → PMF α)
    (j : Fin m) (z : α) (F₁ F₂ : (Fin m → α) → PMF β)
    (h : ∀ b : Fin m → α, b j = z → F₁ b = F₂ b) :
    (finPiPMF (Function.update p j (PMF.pure z))).bind F₁ =
      (finPiPMF (Function.update p j (PMF.pure z))).bind F₂ := by
  classical
  ext y; rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun b ↦ ?_
  by_cases hbj : b j = z
  · rw [h b hbj]
  · have hzero : finPiPMF (Function.update p j (PMF.pure z)) b = 0 := by
      rw [finPiPMF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        Function.update_self, PMF.pure_apply,
        ite_eq_right_iff.mpr (fun heq ↦ False.elim (hbj heq)), zero_mul]
    simp [hzero]

/-- Marginalizing `finPiPMF p` through coordinate `t` reduces to `p t`. -/
theorem finPiPMF_eval_bind {α β : Type*} {T : ℕ} (p : Fin T → PMF α) (t : Fin T)
    (F : α → PMF β) : (finPiPMF p).bind (fun g ↦ F (g t)) = (p t).bind F := by
  have hupd : Function.update p t (p t) = p := funext fun j ↦ by
    by_cases hj : j = t <;> simp [hj]
  calc (finPiPMF p).bind (fun g ↦ F (g t))
      = (finPiPMF (Function.update p t (p t))).bind (fun g ↦ F (g t)) := by rw [hupd]
    _ = (p t).bind fun y ↦ (finPiPMF (Function.update p t (PMF.pure y))).bind
          (fun g ↦ F (g t)) := by rw [← bind_finPiPMF_update_pure, PMF.bind_bind]
    _ = (p t).bind fun y ↦ (finPiPMF (Function.update p t (PMF.pure y))).bind (fun _ ↦ F y) :=
        congrArg (PMF.bind (p t)) (funext fun y ↦
          finPiPMF_update_pure_bind_congr p t y _ _ fun g hgt ↦ by rw [hgt])
    _ = (p t).bind F := by simp_rw [PMF.bind_const]

/-- Split `finPiPMF` on `Fin (k + 1)` into `Fin k` followed by `Fin.last k` via `Fin.snoc`. -/
theorem finPiPMF_succ_bind {α β : Type*} {k : ℕ} (p : Fin (k + 1) → PMF α)
    (F : (Fin (k + 1) → α) → PMF β) :
    (finPiPMF p).bind F = (finPiPMF fun a : Fin k ↦ p a.castSucc).bind fun x ↦
      (p (Fin.last k)).bind fun y ↦ F (@Fin.snoc k (fun _ ↦ α) x y) := by
  ext z; rw [PMF.bind_apply, PMF.bind_apply]
  let e : (Fin k → α) × α ≃ (Fin (k + 1) → α) :=
    (Equiv.prodComm (Fin k → α) α).trans (Fin.snocEquiv fun _ ↦ α)
  rw [← e.tsum_eq, tsum_prod']
  refine tsum_congr fun x ↦ ?_
  rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  have he : e (x, y) = @Fin.snoc k (fun _ ↦ α) x y := rfl
  rw [he, finPiPMF_apply, finPiPMF_apply, Fin.prod_univ_castSucc, ← mul_assoc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Split `finPiPMF` on `Fin (k + T)` into `Fin k` and `Fin T` via `Fin.append`. -/
theorem finPiPMF_add_bind {α β : Type*} {k T : ℕ} (p : Fin (k + T) → PMF α)
    (F : (Fin (k + T) → α) → PMF β) :
    (finPiPMF p).bind F = (finPiPMF fun a : Fin k ↦ p (Fin.castAdd T a)).bind fun x ↦
      (finPiPMF fun t : Fin T ↦ p (Fin.natAdd k t)).bind fun y ↦ F (Fin.append x y) := by
  ext z; rw [PMF.bind_apply, PMF.bind_apply]
  let e : (Fin k → α) × (Fin T → α) ≃ (Fin (k + T) → α) :=
    { toFun := fun xy ↦ Fin.append xy.1 xy.2
      invFun := fun h ↦ (fun a ↦ h (Fin.castAdd T a), fun t ↦ h (Fin.natAdd k t))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
      right_inv := fun h ↦ funext fun i ↦
        Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i }
  rw [← e.tsum_eq, tsum_prod']
  refine tsum_congr fun x ↦ ?_
  rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  dsimp only [e]
  rw [finPiPMF_apply, finPiPMF_apply, finPiPMF_apply, Fin.prod_univ_add, ← mul_assoc]
  simp [Fin.append_left, Fin.append_right]

/-- Pull a finite sum over `Fin T` inside a `PMF.bind` evaluation at `true`. -/
theorem sum_fin_pmf_bind_true {α : Type*} {T : ℕ} (P : PMF α) (g : Fin T → α → PMF Bool) :
    ∑ j : Fin T, (P.bind (g j)) true = ∑' x : α, P x * ∑ j : Fin T, g j x true := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp_rw [Fin.sum_univ_succ, ih (fun j ↦ g j.succ), PMF.bind_apply, mul_add]; rw [← tsum_add]

/-- Sum of `true`-masses over `Fin T` when all branches except `t` return `PMF.pure false`. -/
theorem sum_fin_ite_pure_false_true {T : ℕ} (t : Fin T) (P : PMF Bool) :
    ∑ j : Fin T, (if t ≠ j then PMF.pure false else P) true = P true := by
  have hpt : ∀ j : Fin T,
      (if t ≠ j then PMF.pure false else P) true = if j = t then P true else 0 := fun j ↦ by
    by_cases h : j = t <;> simp [h, Ne.symm]
  simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Updating a constant `uniformPMF` family with `uniformPMF` leaves it unchanged. -/
theorem finPiPMF_uniform_update_self {α : Type*} [Fintype α] [Nonempty α] {T : ℕ} (j : Fin T) :
    Function.update (fun _ : Fin T ↦ uniformPMF α) j (uniformPMF α) =
      fun _ : Fin T ↦ uniformPMF α := by
  ext t; by_cases h : t = j <;> simp [h]

/-- Reindex a `PMF.bind` from `uniformPMF α` along an equivalence `e : α ≃ β`. -/
theorem uniformPMF_bind_equiv {α β γ : Type*} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] (e : α ≃ β) (F : α → PMF γ) :
    (uniformPMF α).bind F = (uniformPMF β).bind fun b ↦ F (e.symm b) := by
  have h : (uniformPMF α).bind F = ((uniformPMF α).map e).bind fun b ↦ F (e.symm b) := by
    rw [PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun a ↦ congrArg F (e.symm_apply_apply a).symm)
  rwa [uniformPMF_map_equiv e] at h

private lemma hybridPairs_update_uniform {q n k T : ℕ} [NeZero q] [NeZero n]
    {State : Type*} (H : DomainHash State n T) (iv : Fin 32 → UInt8) (pk : PublicKey q n k T)
    {L : ℕ} (full : Fin L → Fin n → Bool) (i : Fin L) (η : ℕ) :
    Function.update (fun p : Fin L ↦ if p.val < i.val then
        uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
      else encPairAtPMF q n k T η H iv pk full p)
      i (uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)) =
    fun p : Fin L ↦ if p.val < i.val + 1 then
      uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
    else encPairAtPMF q n k T η H iv pk full p := by
  ext p; by_cases hp : p = i
  · subst hp; simp
  · rw [Function.update_of_ne hp]
    have hne : p.val ≠ i.val := fun h ↦ hp (Fin.ext h)
    have hiff : (p.val < i.val) ↔ (p.val < i.val + 1) := by omega
    simp [hiff]

private lemma hybridPairs_update_enc {q n k T : ℕ} [NeZero q] [NeZero n]
    {State : Type*} (H : DomainHash State n T) (iv : Fin 32 → UInt8) (pk : PublicKey q n k T)
    {L : ℕ} (full : Fin L → Fin n → Bool) (i : Fin L) (η : ℕ) :
    Function.update (fun p : Fin L ↦ if p.val < i.val then
        uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
      else encPairAtPMF q n k T η H iv pk full p) i (encPairAtPMF q n k T η H iv pk full i) =
    fun p : Fin L ↦ if p.val < i.val then
      uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
    else encPairAtPMF q n k T η H iv pk full p := by
  ext p; by_cases hp : p = i <;> simp [hp]

private lemma uniformPMF_pair_addRight {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [AddCommGroup β] (c : β) :
    (uniformPMF (α × β)).map (fun uv ↦ (uv.1, uv.2 + c)) = uniformPMF (α × β) :=
  uniformPMF_map_equiv (Equiv.prodCongr (Equiv.refl α) (Equiv.addRight c))

end PmfCombinators

/-! ### Uniform-key hybrid games `G_i` (`0 ≤ i ≤ ν + ℓ`) -/

section UniformHybridGames

/-- Uniform-key ciphertext hybrid challenger execution at index `i` (`0 ≤ i ≤ ν + ℓ`): the first
`i` ciphertext pairs are uniform and the remaining pairs are encrypted honestly from the real
plaintexts and nonce (Theorem 8.3 proof, line 778). -/
def prHybridRun (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : ℕ) (pk : PublicKey q n k T) : PMF Bool :=
  (A₁ pk).bind fun (m, st) ↦ (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
    (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
      (finPiPMF fun p : Fin (ν + ℓ) ↦
        if p.val < i then uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
        else encPairAtPMF q n k T η H iv pk (prependBlocks pad m) p).bind fun pairs ↦
        A₂ (st, iv, pairs)

/-- Definitional expansion of `prHybridRun`. -/
theorem prHybridRun_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : ℕ) (pk : PublicKey q n k T) :
    prHybridRun q n k T η ν ℓ H A₁ A₂ i pk =
      (A₁ pk).bind fun (m, st) ↦ (uniformPMF (Fin 32 → UInt8)).bind fun iv ↦
        (uniformPMF (Fin ν → Fin n → Bool)).bind fun pad ↦
          (finPiPMF fun p : Fin (ν + ℓ) ↦
            if p.val < i then uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
            else encPairAtPMF q n k T η H iv pk (prependBlocks pad m) p).bind fun pairs ↦
            A₂ (st, iv, pairs) := by rfl

/-- At `i = 0`, `prHybridRun` coincides with `prRunReal`. -/
@[simp] theorem prHybridRun_zero (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (pk : PublicKey q n k T) :
    prHybridRun q n k T η ν ℓ H A₁ A₂ 0 pk = prRunReal q n k T η ν ℓ H A₁ A₂ pk := by
  rw [prHybridRun_def, prRunReal_def]
  refine congrArg (PMF.bind _) (funext fun (m, _) ↦ congrArg (PMF.bind _) (funext fun iv ↦
    congrArg (PMF.bind _) (funext fun pad ↦ ?_)))
  simp only [Nat.not_lt_zero, ↓reduceIte]
  rw [← finPiPMF_encBlockCoins_map_encStream q n k T η H iv pk (prependBlocks pad m),
    PMF.bind_map]; rfl

/-- At `i = ν + ℓ`, `prHybridRun` coincides with `prRunIdeal`. -/
@[simp] theorem prHybridRun_last (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (pk : PublicKey q n k T) :
    prHybridRun q n k T η ν ℓ H A₁ A₂ (ν + ℓ) pk = prRunIdeal q n k T ν ℓ A₁ A₂ pk := by
  rw [prHybridRun_def, prRunIdeal_def]
  refine congrArg (PMF.bind _) (funext fun (m, _) ↦ congrArg (PMF.bind _) (funext fun iv ↦ ?_))
  have hpad : ∀ pad : Fin ν → Fin n → Bool, (finPiPMF fun p : Fin (ν + ℓ) ↦
      if p.val < ν + ℓ then uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
      else encPairAtPMF q n k T η H iv pk (prependBlocks pad m) p) =
      finPiPMF fun _ : Fin (ν + ℓ) ↦
        uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n) :=
    fun _ ↦ congrArg finPiPMF (funext fun p ↦ ite_eq_left p.isLt)
  simp_rw [hpad, PMF.bind_const]

/-- Uniform-key ciphertext hybrid game `G_i` (`0 ≤ i ≤ ν + ℓ`) with `pk ← pkUniformPMF`
(Theorem 8.3 proof, line 778). -/
def prUniformHybridGame (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : ℕ) : PMF Bool :=
  (pkUniformPMF q n k T).bind (prHybridRun q n k T η ν ℓ H A₁ A₂ i)

/-- Definitional expansion of `prUniformHybridGame`. -/
theorem prUniformHybridGame_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : ℕ) :
    prUniformHybridGame q n k T η ν ℓ H A₁ A₂ i =
      (pkUniformPMF q n k T).bind (prHybridRun q n k T η ν ℓ H A₁ A₂ i) := by rfl

/-- At `i = 0`, `prUniformHybridGame` equals the uniform-key real ciphertext game. -/
@[simp] theorem prUniformHybridGame_zero (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) :
    prUniformHybridGame q n k T η ν ℓ H A₁ A₂ 0 =
      (pkUniformPMF q n k T).bind (prRunReal q n k T η ν ℓ H A₁ A₂) :=
  congrArg (PMF.bind _) (funext (prHybridRun_zero q n k T η ν ℓ H A₁ A₂))

/-- At `i = ν + ℓ`, `prUniformHybridGame` equals the uniform-key ideal ciphertext game. -/
@[simp] theorem prUniformHybridGame_last (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₁ : PublicKey q n k T → PMF ((Fin ℓ → Fin n → Bool) × St))
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) :
    prUniformHybridGame q n k T η ν ℓ H A₁ A₂ (ν + ℓ) =
      (pkUniformPMF q n k T).bind (prRunIdeal q n k T ν ℓ A₁ A₂) :=
  congrArg (PMF.bind _) (funext (prHybridRun_last q n k T η ν ℓ H A₁ A₂))

/-- Ciphertext hybrid suffix fixing pair `i` to `uv`, sampling uniform pairs for `p < i` and
honest `encPairAtPMF` pairs for `p > i`, and running `A₂`. -/
def prHybridTail (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    (i : Fin (ν + ℓ)) (pk : PublicKey q n k T) (st : St) (iv : Fin 32 → UInt8)
    (full : Fin (ν + ℓ) → Fin n → Bool)
    (uv : (Fin k → NegacyclicRing q n) × NegacyclicRing q n) : PMF Bool :=
  (finPiPMF (Function.update (fun p : Fin (ν + ℓ) ↦
    if p.val < i.val then uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
    else encPairAtPMF q n k T η H iv pk full p) i (PMF.pure uv))).bind fun pairs ↦
    A₂ (st, iv, pairs)

/-- Definitional expansion of `prHybridTail`. -/
theorem prHybridTail_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    (i : Fin (ν + ℓ)) (pk : PublicKey q n k T) (st : St) (iv : Fin 32 → UInt8)
    (full : Fin (ν + ℓ) → Fin n → Bool)
    (uv : (Fin k → NegacyclicRing q n) × NegacyclicRing q n) :
    prHybridTail q n k T η ν ℓ H A₂ i pk st iv full uv =
      (finPiPMF (Function.update (fun p : Fin (ν + ℓ) ↦
        if p.val < i.val then uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
        else encPairAtPMF q n k T η H iv pk full p) i (PMF.pure uv))).bind fun pairs ↦
        A₂ (st, iv, pairs) := by rfl

/-- Fixed-transcript ciphertext hybrid suffix starting from cutoff `cutoff`, given `(pk, st, iv,
full)`. -/
def hybridBlockRun (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    (cutoff : ℕ) (pk : PublicKey q n k T) (st : St) (iv : Fin 32 → UInt8)
    (full : Fin (ν + ℓ) → Fin n → Bool) : PMF Bool :=
  (finPiPMF fun p : Fin (ν + ℓ) ↦ if p.val < cutoff then
    uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
  else encPairAtPMF q n k T η H iv pk full p).bind fun pairs ↦ A₂ (st, iv, pairs)

/-- Definitional expansion of `hybridBlockRun`. -/
theorem hybridBlockRun_def (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n] {State St : Type*}
    (H : DomainHash State n T) (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool)
    (cutoff : ℕ) (pk : PublicKey q n k T) (st : St) (iv : Fin 32 → UInt8)
    (full : Fin (ν + ℓ) → Fin n → Bool) :
    hybridBlockRun q n k T η ν ℓ H A₂ cutoff pk st iv full =
      (finPiPMF fun p : Fin (ν + ℓ) ↦ if p.val < cutoff then
        uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
      else encPairAtPMF q n k T η H iv pk full p).bind fun pairs ↦ A₂ (st, iv, pairs) := by
  rfl

/-- Binding fresh encryption coins into `prHybridTail ... i` yields `hybridBlockRun ... i.val`. -/
theorem encBlockCoins_bind_prHybridTail (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ))
    (pk : PublicKey q n k T) (st : St) (iv : Fin 32 → UInt8) (full : Fin (ν + ℓ) → Fin n → Bool) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    ((encBlockCoinsPMF n k η hn).bind fun coins ↦
      prHybridTail q n k T η ν ℓ H A₂ i pk st iv full
        (pk.1ᵀ *ᵥ redModqVec q n coins.1 + redModqVec q n coins.2.1,
          vecInner (pk.2 (blockSelector H iv full i)) (redModqVec q n coins.1) +
            redModq q n coins.2.2 +
            encodeBitPoly q n hn (fun c ↦ xor (full i c) (blockMask H iv full i c)))) =
      hybridBlockRun q n k T η ν ℓ H A₂ i.val pk st iv full := by
  intro hn
  let base : Fin (ν + ℓ) → PMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n) :=
    fun p ↦ if p.val < i.val then uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
      else encPairAtPMF q n k T η H iv pk full p
  have hpair : ∀ coins : (Fin k → NegacyclicIntRing n) ×
      (Fin k → NegacyclicIntRing n) × NegacyclicIntRing n,
      (pk.1ᵀ *ᵥ redModqVec q n coins.1 + redModqVec q n coins.2.1,
        vecInner (pk.2 (blockSelector H iv full i)) (redModqVec q n coins.1) +
          redModq q n coins.2.2 +
          encodeBitPoly q n hn (fun c ↦ xor (full i c) (blockMask H iv full i c))) =
      encBlockAt hn H (chainState H iv full i.val) pk.1 pk.2 (redModqVec q n coins.1)
        (redModqVec q n coins.2.1) (redModq q n coins.2.2) (full i) := fun _ ↦ by
    rw [encBlockAt_def, encBlock_def, blockMask_def, ← blockSelector_def]
  simp only [prHybridTail_def, hybridBlockRun_def]
  simp_rw [hpair, ← PMF.bind_bind]
  refine congrArg (PMF.bind · (fun pairs ↦ A₂ (st, iv, pairs))) ?_
  have hmap : ((encBlockCoinsPMF n k η hn).bind fun coins ↦
      finPiPMF (Function.update base i (PMF.pure (encBlockAt hn H (chainState H iv full i.val)
        pk.1 pk.2 (redModqVec q n coins.1) (redModqVec q n coins.2.1)
        (redModq q n coins.2.2) (full i))))) =
      (encPairAtPMF q n k T η H iv pk full i).bind fun uv ↦
        finPiPMF (Function.update base i (PMF.pure uv)) := by
    rw [encPairAtPMF_def, PMF.bind_map]; rfl
  change ((encBlockCoinsPMF n k η hn).bind fun coins ↦
    finPiPMF (Function.update base i (PMF.pure _))) = _
  rw [hmap, bind_finPiPMF_update_pure, hybridPairs_update_enc]

/-- Binding a uniform ciphertext pair shifted by the masked bit polynomial into `prHybridTail ... i`
yields `hybridBlockRun ... (i.val + 1)`. -/
theorem uniform_bind_prHybridTail (q n k T η ν ℓ : ℕ) [NeZero q] [NeZero n]
    {State St : Type*} (H : DomainHash State n T)
    (A₂ : St × StreamCT q n k (ν + ℓ) → PMF Bool) (i : Fin (ν + ℓ))
    (pk : PublicKey q n k T) (st : St) (iv : Fin 32 → UInt8) (full : Fin (ν + ℓ) → Fin n → Bool) :
    let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    let U := uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
    (U.bind fun uv ↦ prHybridTail q n k T η ν ℓ H A₂ i pk st iv full (uv.1, uv.2 +
      encodeBitPoly q n hn (fun c ↦ xor (full i c) (blockMask H iv full i c)))) =
      hybridBlockRun q n k T η ν ℓ H A₂ (i.val + 1) pk st iv full := by
  intro hn U
  let c := encodeBitPoly q n hn (fun col ↦ xor (full i col) (blockMask H iv full i col))
  let base : Fin (ν + ℓ) → PMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n) :=
    fun p ↦ if p.val < i.val then uniformPMF ((Fin k → NegacyclicRing q n) × NegacyclicRing q n)
      else encPairAtPMF q n k T η H iv pk full p
  simp only [prHybridTail_def, hybridBlockRun_def, ← PMF.bind_bind]
  refine congrArg (PMF.bind · (fun pairs ↦ A₂ (st, iv, pairs))) ?_
  have hmap : (U.bind fun uv ↦ finPiPMF (Function.update base i (PMF.pure (uv.1, uv.2 + c)))) =
      (U.map fun uv ↦ (uv.1, uv.2 + c)).bind fun uv ↦
        finPiPMF (Function.update base i (PMF.pure uv)) := by rw [PMF.bind_map]; rfl
  change (U.bind fun uv ↦ finPiPMF (Function.update base i (PMF.pure (uv.1, uv.2 + c)))) = _
  rw [hmap, uniformPMF_pair_addRight c, bind_finPiPMF_update_pure, hybridPairs_update_uniform]

end UniformHybridGames

end Papers.arxiv_2609_38668

end
