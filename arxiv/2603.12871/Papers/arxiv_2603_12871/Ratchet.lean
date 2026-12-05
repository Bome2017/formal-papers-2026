module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schadt, Christoph Coijanovic,
   Thorsten Strufe, "FoSAM: Forward Secret Messaging in Ad-Hoc Networks", arXiv:2603.12871,
   https://arxiv.org/abs/2603.12871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12871.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT

/-!
# FoSAM Asymmetric Ratchet (Algorithms 2–5) and Correctness

This module formalizes Canetti's HIBE-to-ke-PKE transformation combined with KEM–DEM hybrid
encryption as specified in Section 5.2 of *FoSAM: Forward Secret Messaging in Ad-Hoc Networks*
(`arXiv:2603.12871`, Algorithms 2–5, `main.tex:508–552`).

## Main definitions

* `Papers.arxiv_2603_12871.encKeyStack`: canonical framing encoding of the DFS key stack.
* `Papers.arxiv_2603_12871.fosamKeyGen`: Algorithm 2 (`FS.KeyGen`, `main.tex:508–517`).
* `Papers.arxiv_2603_12871.fosamUpdate`: Algorithm 3 (`FS.Update`, `main.tex:519–532`).
* `Papers.arxiv_2603_12871.fosamEncrypt`: Algorithm 4 (`FS.Encrypt`, `main.tex:534–542`).
* `Papers.arxiv_2603_12871.fosamDecrypt`: Algorithm 5 (`FS.Decrypt`, `main.tex:544–552`).
* `Papers.arxiv_2603_12871.fosamKePKE`: the assembled `ke-PKE` scheme.
* `Papers.arxiv_2603_12871.skGenStack`: independent `HIBE.SkGen` sampling over a list of
  tree identities.

## Main results

* `Papers.arxiv_2603_12871.eval_fosamUpdateIter_eq_skGenStack`: under HIBE delegation
  invariance, iterating `FS.Update` `t` times from `FS.KeyGen` yields the exact same key-stack
  distribution as calling `HIBE.SkGen` directly on `stackIds (depth n) t`.
* `Papers.arxiv_2603_12871.eval_fosamKeyGen_updateIter`: joint `(pk, sk_t)` simulation law.
* `Papers.arxiv_2603_12871.fosamKePKE_correct`: full `ke-PKE` correctness (Definition 1,
  `main.tex:239`) for every epoch `t < totalEpochs (depth n)`.
* `Papers.arxiv_2603_12871.isPPTOn_fosamKeyGen`, `isPPTOn_fosamUpdate_fixed`,
  `isPPTOn_fosamEncrypt_fixed`: uniform strict PPT efficiency certificates.
-/

public section

namespace Papers.arxiv_2603_12871

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Key-Stack Framing and Algorithms 2–5 (`main.tex:508–552`) -/

/-- Canonical framing encoding of the DFS stack of HIBE `(usk, udk)` key pairs (stack top at
list head). -/
abbrev encKeyStack : List (List Bool × List Bool) ↪ List Bool :=
  encList (encPair encBits encBits)

/-- Algorithm 2 (`FS.KeyGen`, `main.tex:508–517`): run `(pk, msk) ← HIBE.KeyGen`, derive the
root key `(usk₀, udk₀) ← HIBE.SkGen(msk, [])`, and return `(pk, [(usk₀, udk₀)])`. -/
def fosamKeyGen (H : HIBE) (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let keys ← H.keyGen n
  let rootKey ← H.skGen n keys.2 []
  return (keys.1, encKeyStack [rootKey])

/-- Algorithm 3 (`FS.Update`, `main.tex:519–532`): advance the DFS key stack from epoch `t` to
`t + 1`. If `epochId (depth n) t` is a leaf, pop the top key; otherwise delegate to its right
and left children and push them onto the stack (with the left child on top). -/
def fosamUpdate (H : HIBE) (depth : ℕ → ℕ) (n t : ℕ) (sk : List Bool) :
    ProbComp (List Bool) :=
  let id := epochId (depth n) t
  if sk.isEmpty then
    pure []
  else if isLeaf (depth n) id then
    pure (dropFrame sk)
  else do
    let top := unframe sk
    let usk := unframe top
    let udk := dropFrame top
    let rest := dropFrame sk
    let rightKey ← H.del n usk udk id (rightChild id)
    let leftKey ← H.del n usk udk id (leftChild id)
    return (frame (encPair encBits encBits leftKey) ++
      (frame (encPair encBits encBits rightKey) ++ rest))

/-- Algorithm 4 (`FS.Encrypt`, `main.tex:534–542`): encapsulate `(K, C) ← HIBE.Enc(pk, id(t))`,
encrypt `C' ← AES.Encrypt(h(K), m)`, and return `(C, C')`. -/
def fosamEncrypt (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (n t : ℕ) (pk m : List Bool) : ProbComp (List Bool) := do
  let kc ← H.enc n pk (epochId (depth n) t)
  let c' ← E.encrypt n (E.kdf n kc.1) m
  return encPair encBits encBits (kc.2, c')

/-- Algorithm 5 (`FS.Decrypt`, `main.tex:544–552`): extract the top secret key `usk` from the
stack, decapsulate `K ← HIBE.Dec(usk, id(t), C)`, and return `AES.Decrypt(h(K), C')`. -/
def fosamDecrypt (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (n t : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  if sk.isEmpty then
    none
  else if encPair encBits encBits (unframe ct, dropFrame ct) == ct then do
    let top := unframe sk
    let usk := unframe top
    let k ← H.dec n usk (epochId (depth n) t) (unframe ct)
    E.decrypt n (E.kdf n k) (dropFrame ct)
  else
    none

/-- The FoSAM `ke-PKE` scheme assembled from a HIBE `H`, symmetric cipher `E`, and tree depth
schedule `depth` (`main.tex:508–552`). -/
def fosamKePKE (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ) : KePKE where
  keyGen := fosamKeyGen H
  update := fosamUpdate H depth
  encrypt := fosamEncrypt H E depth
  decrypt := fosamDecrypt H E depth

/-- Independent `HIBE.SkGen` sampling for every identity in a list `ids`. -/
def skGenStack (H : HIBE) (n : ℕ) (msk : List Bool) :
    List EpochId → ProbComp (List (List Bool × List Bool))
  | [] => pure []
  | id :: rest => do
    let key ← H.skGen n msk id
    let keys ← skGenStack H n msk rest
    return key :: keys

/-! ### Basic Equation and Framing Lemmas -/

@[simp] theorem encKeyStack_nil : encKeyStack [] = [] := by
  simp only [encKeyStack, encList_nil]

theorem encKeyStack_cons (top : List Bool × List Bool)
    (rest : List (List Bool × List Bool)) :
    encKeyStack (top :: rest) =
      frame (encPair encBits encBits top) ++ encKeyStack rest := by
  simp only [encKeyStack, encList_cons]

@[simp] theorem fosamKePKE_keyGen (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ) :
    (fosamKePKE H E depth).keyGen = fosamKeyGen H := by rfl

@[simp] theorem fosamKePKE_update (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ) :
    (fosamKePKE H E depth).update = fosamUpdate H depth := by rfl

@[simp] theorem fosamKePKE_encrypt (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ) :
    (fosamKePKE H E depth).encrypt = fosamEncrypt H E depth := by rfl

@[simp] theorem fosamKePKE_decrypt (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ) :
    (fosamKePKE H E depth).decrypt = fosamDecrypt H E depth := by rfl

@[simp] theorem skGenStack_nil (H : HIBE) (n : ℕ) (msk : List Bool) :
    skGenStack H n msk [] = pure [] := by rfl

@[simp] theorem skGenStack_cons (H : HIBE) (n : ℕ) (msk : List Bool)
    (id : EpochId) (rest : List EpochId) :
    skGenStack H n msk (id :: rest) = (do
      let key ← H.skGen n msk id
      let keys ← skGenStack H n msk rest
      return key :: keys) := by rfl

theorem eval_fosamKeyGen (H : HIBE) (n : ℕ) :
    ProbComp.eval (fosamKeyGen H n) =
      (ProbComp.eval (H.keyGen n)).bind fun keys =>
        (ProbComp.eval (H.skGen n keys.2 [])).map fun rootKey =>
          (keys.1, encKeyStack [rootKey]) := by
  simp only [fosamKeyGen, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

theorem eval_fosamEncrypt (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (n t : ℕ) (pk m : List Bool) :
    ProbComp.eval (fosamEncrypt H E depth n t pk m) =
      (ProbComp.eval (H.enc n pk (epochId (depth n) t))).bind fun kc =>
        (ProbComp.eval (E.encrypt n (E.kdf n kc.1) m)).map fun c' =>
          encPair encBits encBits (kc.2, c') := by
  simp only [fosamEncrypt, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

private theorem encKeyStack_cons_isEmpty (top : List Bool × List Bool)
    (rest : List (List Bool × List Bool)) :
    (encKeyStack (top :: rest)).isEmpty = false := by
  simp only [encKeyStack, encList_cons, List.isEmpty_eq_false_iff]
  exact List.append_ne_nil_of_left_ne_nil (frame_ne_nil _) _

private theorem unframe_encKeyStack_cons (top : List Bool × List Bool)
    (rest : List (List Bool × List Bool)) :
    unframe (encKeyStack (top :: rest)) = encPair encBits encBits top := by
  simp only [encKeyStack, encList_cons, unframe_frame_append]

private theorem dropFrame_encKeyStack_cons (top : List Bool × List Bool)
    (rest : List (List Bool × List Bool)) :
    dropFrame (encKeyStack (top :: rest)) = encKeyStack rest := by
  simp only [encKeyStack, encList_cons, dropFrame_frame_append]

private theorem unframe_encPair_bits (a b : List Bool) :
    unframe (encPair encBits encBits (a, b)) = a := by
  simp only [encPair_apply, encBits_apply, unframe_frame_append]

private theorem dropFrame_encPair_bits (a b : List Bool) :
    dropFrame (encPair encBits encBits (a, b)) = b := by
  simp only [encPair_apply, encBits_apply, dropFrame_frame_append]

private theorem pmf_bind_congr_support {α β : Type*} {p : PMF α} {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · have hsupp : a ∈ p.support := by simpa [PMF.mem_support_iff] using ha
    rw [h a hsupp]

/-! ### Master Stack-Simulation Theorem (`DelegationInvariant`) -/

/-- Under HIBE delegation invariance, applying `FS.Update` `t` times to the root secret key
produces the exact same distribution as sampling independent `HIBE.SkGen` keys for every
identity in `stackIds (depth n) t`. -/
theorem eval_fosamUpdateIter_eq_skGenStack
    {H : HIBE} {E : SymCipher} {depth : ℕ → ℕ}
    (hDel : H.DelegationInvariant depth)
    {n : ℕ} {pk msk : List Bool}
    (hkeys : (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support)
    (t : ℕ) (ht : t ≤ totalEpochs (depth n)) :
    ((ProbComp.eval (H.skGen n msk [])).bind fun rootKey =>
      ProbComp.eval ((fosamKePKE H E depth).updateIter n t (encKeyStack [rootKey]))) =
    (ProbComp.eval (skGenStack H n msk (stackIds (depth n) t))).map encKeyStack := by
  induction t with
  | zero =>
    simp only [KePKE.updateIter_zero, ProbComp.eval_pure, stackIds_zero, skGenStack_cons,
      skGenStack_nil, ProbComp.eval_bind, PMF.map_bind, PMF.pure_bind, PMF.pure_map]
  | succ t ih =>
    have ht_lt : t < totalEpochs (depth n) := Nat.lt_of_succ_le ht
    have hhead : (stackIds (depth n) t).head? = some (epochId (depth n) t) :=
      stackIds_head? ht_lt
    cases hst : stackIds (depth n) t with
    | nil =>
      rw [hst] at hhead
      cases hhead
    | cons eid rest =>
      rw [hst, List.head?_cons, Option.some.injEq] at hhead
      have ih' := ih (Nat.le_of_lt ht_lt)
      rw [hst] at ih'
      calc ((ProbComp.eval (H.skGen n msk [])).bind fun rootKey =>
              ProbComp.eval ((fosamKePKE H E depth).updateIter n (t + 1)
                (encKeyStack [rootKey])))
          = ((ProbComp.eval (H.skGen n msk [])).bind fun rootKey =>
              (ProbComp.eval ((fosamKePKE H E depth).updateIter n t
                (encKeyStack [rootKey]))).bind fun sk =>
                ProbComp.eval (fosamUpdate H depth n t sk)) := by
            simp only [KePKE.updateIter_succ, fosamKePKE_update, ProbComp.eval_bind]
        _ = (((ProbComp.eval (H.skGen n msk [])).bind fun rootKey =>
              ProbComp.eval ((fosamKePKE H E depth).updateIter n t
                (encKeyStack [rootKey]))).bind fun sk =>
              ProbComp.eval (fosamUpdate H depth n t sk)) := by
            rw [PMF.bind_bind]
        _ = (((ProbComp.eval (skGenStack H n msk (eid :: rest))).map encKeyStack).bind fun sk =>
              ProbComp.eval (fosamUpdate H depth n t sk)) := by
            rw [ih']
        _ = (ProbComp.eval (skGenStack H n msk (stackIds (depth n) (t + 1)))).map encKeyStack := by
            rw [stackIds_succ, hst]
            simp only [skGenStack_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
              PMF.map_bind, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
            by_cases hlt : eid.length < depth n
            · -- Internal node: delegate right and left children and apply `hDel`.
              have hnotLeaf : isLeaf (depth n) eid = false :=
                (isLeaf_eq_false_iff (depth n) eid).mpr hlt
              rw [stackStep_cons_lt hlt]
              simp only [skGenStack_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
                PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
              have hstep : ∀ topKey ∈ (ProbComp.eval (H.skGen n msk eid)).support,
                  ((ProbComp.eval (skGenStack H n msk rest)).bind fun restKeys =>
                    ProbComp.eval (fosamUpdate H depth n t (encKeyStack (topKey :: restKeys)))) =
                  ((ProbComp.eval (H.skGen n msk (leftChild eid))).bind fun leftKey =>
                    (ProbComp.eval (H.skGen n msk (rightChild eid))).bind fun rightKey =>
                      (ProbComp.eval (skGenStack H n msk rest)).bind fun restKeys =>
                        PMF.pure (encKeyStack (leftKey :: rightKey :: restKeys))) := by
                rintro ⟨usk, udk⟩ htop
                have hdelR : ProbComp.eval (H.del n usk udk eid (rightChild eid)) =
                    ProbComp.eval (H.skGen n msk (rightChild eid)) :=
                  (H.delegationInvariant_iff depth).mp hDel n pk msk hkeys eid hlt usk udk htop true
                have hdelL : ProbComp.eval (H.del n usk udk eid (leftChild eid)) =
                    ProbComp.eval (H.skGen n msk (leftChild eid)) :=
                  (H.delegationInvariant_iff depth).mp hDel n pk msk hkeys eid hlt usk udk htop
                    false
                have hupd : ∀ restKeys : List (List Bool × List Bool),
                    ProbComp.eval (fosamUpdate H depth n t
                      (encKeyStack ((usk, udk) :: restKeys))) =
                    (ProbComp.eval (H.skGen n msk (rightChild eid))).bind fun rightKey =>
                      (ProbComp.eval (H.skGen n msk (leftChild eid))).bind fun leftKey =>
                        PMF.pure (encKeyStack (leftKey :: rightKey :: restKeys)) := by
                  intro restKeys
                  simp only [fosamUpdate, ← hhead, encKeyStack_cons_isEmpty, Bool.false_eq_true,
                    ↓reduceIte, hnotLeaf, unframe_encKeyStack_cons, dropFrame_encKeyStack_cons,
                    unframe_encPair_bits, dropFrame_encPair_bits, ProbComp.eval_bind,
                    ProbComp.eval_pure, hdelR, hdelL]
                  simp only [encKeyStack, encList_cons]
                simp only [hupd]
                pmf_swap
              rw [pmf_bind_congr_support hstep, PMF.bind_const]
            · -- Leaf node: pop top key and marginalize out `H.skGen n msk eid`.
              have hge : depth n ≤ eid.length := by omega
              have hLeaf : isLeaf (depth n) eid = true :=
                (isLeaf_eq_true_iff (depth n) eid).mpr hge
              rw [stackStep_cons_ge hge]
              have hupd : ∀ (topKey : List Bool × List Bool)
                  (restKeys : List (List Bool × List Bool)),
                  ProbComp.eval (fosamUpdate H depth n t (encKeyStack (topKey :: restKeys))) =
                  PMF.pure (encKeyStack restKeys) := by
                intro topKey restKeys
                simp only [fosamUpdate, ← hhead, encKeyStack_cons_isEmpty, Bool.false_eq_true,
                  ↓reduceIte, hLeaf, dropFrame_encKeyStack_cons, ProbComp.eval_pure]
              simp only [hupd, PMF.bind_const]
              rfl

/-- Joint `(pk, sk_t)` simulation law: generating `(pk, sk₀)` via `FS.KeyGen` and updating `t`
times yields the exact same distribution as sampling `(pk, msk) ← HIBE.KeyGen` and directly
extracting `HIBE.SkGen` keys for `stackIds (depth n) t`. -/
theorem eval_fosamKeyGen_updateIter
    {H : HIBE} {E : SymCipher} {depth : ℕ → ℕ}
    (hDel : H.DelegationInvariant depth) (n t : ℕ) (ht : t ≤ totalEpochs (depth n)) :
    ((ProbComp.eval ((fosamKePKE H E depth).keyGen n)).bind fun keys =>
      (ProbComp.eval ((fosamKePKE H E depth).updateIter n t keys.2)).map fun skₜ =>
        (keys.1, skₜ)) =
    (ProbComp.eval (H.keyGen n)).bind fun keys =>
      (ProbComp.eval (skGenStack H n keys.2 (stackIds (depth n) t))).map fun st =>
        (keys.1, encKeyStack st) := by
  simp only [fosamKePKE_keyGen, eval_fosamKeyGen, PMF.bind_map, PMF.bind_bind]
  refine pmf_bind_congr_support fun keys hkeys => ?_
  have hsim := eval_fosamUpdateIter_eq_skGenStack (E := E) hDel hkeys t ht
  have hmap := congrArg (PMF.map fun skₜ => (keys.1, skₜ)) hsim
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using hmap

/-! ### Full `ke-PKE` Correctness (`main.tex:239, 508–552`) -/

/-- Every stack returned by `skGenStack H n msk (id :: rest)` has its top key in the support of
`H.skGen n msk id`. -/
private theorem head_mem_support_of_mem_skGenStack
    {H : HIBE} {n : ℕ} {msk : List Bool} {id : EpochId} {rest : List EpochId}
    {st : List (List Bool × List Bool)}
    (hst : st ∈ (ProbComp.eval (skGenStack H n msk (id :: rest))).support) :
    ∃ top tl, st = top :: tl ∧ top ∈ (ProbComp.eval (H.skGen n msk id)).support := by
  simp only [skGenStack_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hst
  obtain ⟨top, htop, tl, _, rfl⟩ := hst
  exact ⟨top, tl, rfl, htop⟩

/-- **Correctness of FoSAM's Asymmetric Ratchet** (Definition 1 & Algorithms 2–5,
`main.tex:239, 508–552`): given a correct, delegation-invariant HIBE `H` and a correct symmetric
cipher `E`, `fosamKePKE H E depth` satisfies `KePKE.Correct` for every epoch
`t < totalEpochs (depth n)`. -/
theorem fosamKePKE_correct
    {H : HIBE} {E : SymCipher} {depth : ℕ → ℕ}
    {validMsg : ℕ → List Bool → Prop}
    (hHCorr : H.Correct depth) (hDel : H.DelegationInvariant depth)
    (hECorr : E.Correct validMsg) :
    (fosamKePKE H E depth).Correct (fun n => totalEpochs (depth n)) validMsg := by
  rw [KePKE.correct_iff]
  intro n pk sk₀ hkeyGen t ht skₜ hupd m hm c hc
  -- Relate `(pk, skₜ)` to `(pk, msk)` and `skGenStack` via `eval_fosamKeyGen_updateIter`.
  have hjoint : (pk, skₜ) ∈
      ((ProbComp.eval ((fosamKePKE H E depth).keyGen n)).bind fun keys =>
        (ProbComp.eval ((fosamKePKE H E depth).updateIter n t keys.2)).map fun s =>
          (keys.1, s)).support := by
    rw [PMF.mem_support_bind_iff]
    refine ⟨(pk, sk₀), hkeyGen, ?_⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨skₜ, hupd, rfl⟩
  rw [eval_fosamKeyGen_updateIter hDel n t (Nat.le_of_lt ht), PMF.mem_support_bind_iff] at hjoint
  obtain ⟨⟨pk', msk⟩, hkm, hstMap⟩ := hjoint
  rw [PMF.mem_support_map_iff] at hstMap
  obtain ⟨st, hst, hpkeq⟩ := hstMap
  simp only [Prod.mk.injEq] at hpkeq
  rcases hpkeq with ⟨rfl, rfl⟩
  -- Identify the top of `stackIds (depth n) t` as `epochId (depth n) t`.
  have hhead : (stackIds (depth n) t).head? = some (epochId (depth n) t) := stackIds_head? ht
  cases hids : stackIds (depth n) t with
  | nil =>
    rw [hids] at hhead
    cases hhead
  | cons eid rest =>
    rw [hids, List.head?_cons, Option.some.injEq] at hhead
    rw [hids] at hst
    obtain ⟨⟨usk, udk⟩, tl, rfl, htop⟩ := head_mem_support_of_mem_skGenStack hst
    -- Unpack the ciphertext `c = encPair (ctKem, ctDem)`.
    simp only [fosamKePKE_encrypt, eval_fosamEncrypt, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at hc
    obtain ⟨⟨k, ctKem⟩, hkc, ctDem, hctDem, rfl⟩ := hc
    -- Decapsulate `k` via `hHCorr` and decrypt `m` via `hECorr`.
    have hdecK : H.dec n usk (epochId (depth n) t) ctKem = some k :=
      (H.correct_iff depth).mp hHCorr n pk' msk hkm (epochId (depth n) t) (epochId_length_le ht)
        usk udk (hhead ▸ htop) k ctKem hkc
    have hdecM : E.decrypt n (E.kdf n k) ctDem = some m :=
      (E.correct_iff validMsg).mp hECorr n k m hm ctDem hctDem
    simp only [fosamKePKE_decrypt, fosamDecrypt, encKeyStack_cons_isEmpty, Bool.false_eq_true,
      ↓reduceIte, unframe_encPair_bits, dropFrame_encPair_bits, beq_self_eq_true,
      unframe_encKeyStack_cons, hdecK]
    exact hdecM

/-! ### Uniform Strict PPT Efficiency Certificates -/

/-- `fosamKeyGen H` is uniform strict PPT whenever `H` is PPT. -/
theorem isPPTOn_fosamKeyGen {H : HIBE} (hH : H.IsPPT) :
    IsPPTOn encUnary (encPair encBits encBits) (fosamKeyGen H) := by
  have hkeyGen := hH.keyGen
  have hskGen := hH.skGen
  have hroot : IsPPTOn (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits)
      (fun p => H.skGen p.1 p.2.2 []) := by
    have hprep : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => (p.1, p.2.2, ([] : List Bool)))
        (encPair encUnary (encPair encBits encBits))
        (encPair encUnary (encPair encBits encBits)) := by
      polytime
    exact hskGen.preprocess hprep
  have hstep1 : IsPPTOn encUnary
      (encPair (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits))
      (fun n => do
        let keys ← H.keyGen n
        let rootKey ← H.skGen n keys.2 []
        return ((n, keys), rootKey)) := by
    ppt
  have hpost : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × (List Bool × List Bool) =>
        (q.1.2.1, encKeyStack [q.2]))
      (encPair (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits))
      (encPair encBits encBits) := by
    have h1 : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × (List Bool × List Bool) => q.1.2.1)
        (encPair (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits))
        encBits := by
      polytime
    have h2 : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × (List Bool × List Bool) => encKeyStack [q.2])
        (encPair (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits))
        encBits := by
      have hlist : ComputableInPolyTime
          (fun q : (ℕ × List Bool × List Bool) × (List Bool × List Bool) => [q.2])
          (encPair (encPair encUnary (encPair encBits encBits)) (encPair encBits encBits))
          (encList (encPair encBits encBits)) := by
        polytime
      exact hlist.encoding_comp
    exact h1.prod h2
  refine (hstep1.map hpost).congr fun n => ?_
  simp only [fosamKeyGen, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]

/-- `fosamUpdate H depth` at any fixed epoch `t` (with constant tree depth `D`) is uniform
strict PPT whenever `H` is PPT. -/
theorem isPPTOn_fosamUpdate_constDepth {H : HIBE} (hH : H.IsPPT) (D t : ℕ) :
    IsPPTOn (encPair encUnary encBits) encBits
      (fun p => fosamUpdate H (fun _ => D) p.1 t p.2) := by
  have hdel := hH.del
  set id : EpochId := epochId D t
  by_cases hLeaf : isLeaf D id = true
  · have hdet : ComputableInPolyTime
        (fun p : ℕ × List Bool => if p.2.isEmpty then ([] : List Bool) else dropFrame p.2)
        (encPair encUnary encBits) encBits := by
      polytime
    refine hdet.isPPTOn.congr fun p => ?_
    simp only [fosamUpdate, id, hLeaf, ↓reduceIte]
    split_ifs <;> rfl
  · have hLeafFalse : isLeaf D id = false := Bool.eq_false_iff.mpr hLeaf
    have hdelR : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
        (fun p : ℕ × List Bool =>
          H.del p.1 (unframe (unframe p.2)) (dropFrame (unframe p.2)) id (rightChild id)) := by
      have hprep : ComputableInPolyTime
          (fun p : ℕ × List Bool =>
            (p.1, unframe (unframe p.2), dropFrame (unframe p.2), id, rightChild id))
          (encPair encUnary encBits)
          (encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits)))) := by
        polytime
      exact hdel.preprocess hprep
    have hdelL : IsPPTOn
        (encPair (encPair encUnary encBits) (encPair encBits encBits))
        (encPair encBits encBits)
        (fun q : (ℕ × List Bool) × (List Bool × List Bool) =>
          H.del q.1.1 (unframe (unframe q.1.2)) (dropFrame (unframe q.1.2)) id (leftChild id)) := by
      have hprep : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × (List Bool × List Bool) =>
            (q.1.1, unframe (unframe q.1.2), dropFrame (unframe q.1.2), id, leftChild id))
          (encPair (encPair encUnary encBits) (encPair encBits encBits))
          (encPair encUnary (encPair encBits (encPair encBits (encPair encBits encBits)))) := by
        polytime
      exact hdel.preprocess hprep
    have hbranch : IsPPTOn (encPair encUnary encBits) encBits
        (fun p : ℕ × List Bool => do
          let rightKey ← H.del p.1 (unframe (unframe p.2)) (dropFrame (unframe p.2)) id
            (rightChild id)
          let leftKey ← H.del p.1 (unframe (unframe p.2)) (dropFrame (unframe p.2)) id
            (leftChild id)
          return frame (encPair encBits encBits leftKey) ++
            (frame (encPair encBits encBits rightKey) ++ dropFrame p.2)) := by
      have hcomb : IsPPTOn (encPair encUnary encBits)
          (encPair (encPair (encPair encUnary encBits) (encPair encBits encBits))
            (encPair encBits encBits))
          (fun p : ℕ × List Bool => do
            let rightKey ← H.del p.1 (unframe (unframe p.2)) (dropFrame (unframe p.2)) id
              (rightChild id)
            let leftKey ← H.del p.1 (unframe (unframe p.2)) (dropFrame (unframe p.2)) id
              (leftChild id)
            return ((p, rightKey), leftKey)) := by
        ppt
      have hpost : ComputableInPolyTime
          (fun z : ((ℕ × List Bool) × (List Bool × List Bool)) × (List Bool × List Bool) =>
            frame (encPair encBits encBits z.2) ++
              (frame (encPair encBits encBits z.1.2) ++ dropFrame z.1.1.2))
          (encPair (encPair (encPair encUnary encBits) (encPair encBits encBits))
            (encPair encBits encBits))
          encBits := by
        have htuple : ComputableInPolyTime
            (fun z : ((ℕ × List Bool) × (List Bool × List Bool)) × (List Bool × List Bool) =>
              (z.2, (z.1.2, dropFrame z.1.1.2)))
            (encPair (encPair (encPair encUnary encBits) (encPair encBits encBits))
              (encPair encBits encBits))
            (encPair (encPair encBits encBits)
              (encPair (encPair encBits encBits) encBits)) := by
          polytime
        exact htuple.encoding_comp
      refine (hcomb.map hpost).congr fun p => ?_
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map]
    have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.isEmpty)
        (encPair encUnary encBits) encBool := by
      polytime
    have hnil : IsPPTOn (encPair encUnary encBits) encBits
        (fun _ : ℕ × List Bool => pure ([] : List Bool)) :=
      (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    refine (IsPPTOn.cond hcond hnil hbranch).congr fun p => ?_
    simp only [fosamUpdate, id, hLeafFalse, Bool.false_eq_true, ↓reduceIte]

/-- Iterated `fosamUpdate` for any fixed epoch `t` and constant depth `D` is uniform strict
PPT whenever `H` is PPT. -/
theorem isPPTOn_fosamUpdateIter_constDepth {H : HIBE} {E : SymCipher} (hH : H.IsPPT) (D t : ℕ) :
    IsPPTOn (encPair encUnary encBits) encBits
      (fun p => (fosamKePKE H E (fun _ => D)).updateIter p.1 t p.2) := by
  induction t with
  | zero =>
    have hid : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
        (encPair encUnary encBits) encBits := by polytime
    exact hid.isPPTOn.congr fun p => by simp [KePKE.updateIter_zero]
  | succ t ih =>
    have hupd := isPPTOn_fosamUpdate_constDepth hH D t
    have hcomb : IsPPTOn (encPair encUnary encBits) encBits
        (fun p : ℕ × List Bool => do
          let sk' ← (fosamKePKE H E (fun _ => D)).updateIter p.1 t p.2
          fosamUpdate H (fun _ => D) p.1 t sk') := by
      have hstep1 : IsPPTOn (encPair encUnary encBits)
          (encPair (encPair encUnary encBits) encBits)
          (fun p : ℕ × List Bool => do
            let sk' ← (fosamKePKE H E (fun _ => D)).updateIter p.1 t p.2
            return (p, sk')) := by
        ppt
      have hstep2 : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits
          (fun q : (ℕ × List Bool) × List Bool =>
            fosamUpdate H (fun _ => D) q.1.1 t q.2) := by
        have hprep : ComputableInPolyTime
            (fun q : (ℕ × List Bool) × List Bool => (q.1.1, q.2))
            (encPair (encPair encUnary encBits) encBits) (encPair encUnary encBits) := by
          polytime
        exact hupd.preprocess hprep
      refine (hstep1.bind hstep2).congr fun p => ?_
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine hcomb.congr fun p => ?_
    simp only [KePKE.updateIter_succ, fosamKePKE_update]

end Papers.arxiv_2603_12871
