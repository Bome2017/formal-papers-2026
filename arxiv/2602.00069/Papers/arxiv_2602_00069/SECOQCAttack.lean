module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ailsa Robertson, Christian Schaffner,
   Sebastian R. Verschoor, "Integrity from Algebraic Manipulation Detection in Trusted-Repeater
   QKD Networks", arXiv:2602.00069, https://arxiv.org/abs/2602.00069. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Attack on the SECOQC Cheater-Identification Protocol

Formalization of Appendix A (`sec:disproof`, `main.tex:1165-1291`) of Robertson, Schaffner, and
Verschoor, *Integrity from Algebraic Manipulation Detection in Trusted-Repeater QKD Networks*
(`arXiv:2602.00069`).

When the SECOQC integrity protocol of Salvail et al. [SPD+10] derives a two-time Wegman–Carter MAC
key `κ = (κ₁, κ₂, κ₃)` from an additive secret-sharing output `S = (κ, s)`, an adversary
controlling a single path `P_k` can inject an algebraic shift `Δ₂ ≠ 0` into the one-time-pad
component `κ₂` of share `S_k` during step (1) and add the same shift `Δ₂` to the MAC tag `T` on
path `P_k` during step (2). Bob then accepts the corrupted path `P_k` as honest while rejecting
every honest path `P_i` (`i ≠ k`) as dishonest.

## Main definitions

* `Papers.arxiv_2602_00069.SECOQCOutput`: split secret-sharing output `(κ₁, κ₂, κ₃, s)`
  (`main.tex:1250-1263`).
* `Papers.arxiv_2602_00069.wegmanCarterMAC`: Wegman–Carter MAC `f_{κ₁}(Λ ‖ r) + κ₂`
  (`eq:wcmac`, `main.tex:1254-1256`).
* `Papers.arxiv_2602_00069.secoqcBobAcceptsPath`: Bob's per-path parity and MAC verification
  (`fig:protocol_secowc`, `main.tex:1214-1218`).
* `Papers.arxiv_2602_00069.secoqcAttackShares`,
  `Papers.arxiv_2602_00069.secoqcAttackDelivered`: the adversary's step (1) share shift and
  step (2) tag shift on corrupted path `k` (`main.tex:1258-1281`).

## Main results

* `Papers.arxiv_2602_00069.secoqc_attack_corrupted_path_accepted`: Bob accepts the corrupted
  path `k` and accepts the protocol run (`main.tex:1282-1288`).
* `Papers.arxiv_2602_00069.secoqc_attack_honest_path_rejected`: for every nonzero shift `Δ₂` and
  every honest path `i ≠ k`, Bob rejects path `i` (`main.tex:1289-1290`).
-/

public section

namespace Papers.arxiv_2602_00069

/-- Split output `S = κ₁ ‖ κ₂ ‖ κ₃ ‖ s` of step (1) of the SECOQC protocol (`main.tex:1250-1264`),
where `κ₁` indexes a hash function, `κ₂` and `κ₃` are one-time pads, and `s` is the secret
bitstring in `(ZMod 2)^msgLen`. -/
@[ext]
structure SECOQCOutput (KeyIdx Tag Pad3 : Type*) (msgLen : ℕ) where
  /-- Hash-function index component `κ₁`. -/
  κ₁ : KeyIdx
  /-- First one-time-pad component `κ₂` (used to mask the step (2) MAC tag). -/
  κ₂ : Tag
  /-- Second one-time-pad component `κ₃` (used in step (3)). -/
  κ₃ : Pad3
  /-- Remaining secret bitstring `s`. -/
  secret : Fin msgLen → ZMod 2

namespace SECOQCOutput

variable {KeyIdx Tag Pad3 : Type*} {msgLen : ℕ}

/-- Componentwise additive group structure on `SECOQCOutput` (matching additive/XOR secret sharing
of concatenated bitstrings `κ₁ ‖ κ₂ ‖ κ₃ ‖ s`). -/
instance instAddCommGroup [AddCommGroup KeyIdx] [AddCommGroup Tag] [AddCommGroup Pad3] :
    AddCommGroup (SECOQCOutput KeyIdx Tag Pad3 msgLen) where
  add a b := ⟨a.κ₁ + b.κ₁, a.κ₂ + b.κ₂, a.κ₃ + b.κ₃, a.secret + b.secret⟩
  zero := ⟨0, 0, 0, 0⟩
  neg a := ⟨-a.κ₁, -a.κ₂, -a.κ₃, -a.secret⟩
  sub a b := ⟨a.κ₁ - b.κ₁, a.κ₂ - b.κ₂, a.κ₃ - b.κ₃, a.secret - b.secret⟩
  nsmul n a := ⟨n • a.κ₁, n • a.κ₂, n • a.κ₃, n • a.secret⟩
  zsmul z a := ⟨z • a.κ₁, z • a.κ₂, z • a.κ₃, z • a.secret⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _

@[simp] theorem add_κ₁ [AddCommGroup KeyIdx] [AddCommGroup Tag] [AddCommGroup Pad3]
    (a b : SECOQCOutput KeyIdx Tag Pad3 msgLen) : (a + b).κ₁ = a.κ₁ + b.κ₁ := rfl

@[simp] theorem add_κ₂ [AddCommGroup KeyIdx] [AddCommGroup Tag] [AddCommGroup Pad3]
    (a b : SECOQCOutput KeyIdx Tag Pad3 msgLen) : (a + b).κ₂ = a.κ₂ + b.κ₂ := rfl

@[simp] theorem add_κ₃ [AddCommGroup KeyIdx] [AddCommGroup Tag] [AddCommGroup Pad3]
    (a b : SECOQCOutput KeyIdx Tag Pad3 msgLen) : (a + b).κ₃ = a.κ₃ + b.κ₃ := rfl

@[simp] theorem add_secret [AddCommGroup KeyIdx] [AddCommGroup Tag] [AddCommGroup Pad3]
    (a b : SECOQCOutput KeyIdx Tag Pad3 msgLen) : (a + b).secret = a.secret + b.secret := rfl

@[simp] theorem zero_κ₁ [AddCommGroup KeyIdx] [AddCommGroup Tag] [AddCommGroup Pad3] :
    (0 : SECOQCOutput KeyIdx Tag Pad3 msgLen).κ₁ = 0 := rfl

@[simp] theorem zero_κ₂ [AddCommGroup KeyIdx] [AddCommGroup Tag] [AddCommGroup Pad3] :
    (0 : SECOQCOutput KeyIdx Tag Pad3 msgLen).κ₂ = 0 := rfl

@[simp] theorem zero_κ₃ [AddCommGroup KeyIdx] [AddCommGroup Tag] [AddCommGroup Pad3] :
    (0 : SECOQCOutput KeyIdx Tag Pad3 msgLen).κ₃ = 0 := rfl

@[simp] theorem zero_secret [AddCommGroup KeyIdx] [AddCommGroup Tag] [AddCommGroup Pad3] :
    (0 : SECOQCOutput KeyIdx Tag Pad3 msgLen).secret = 0 := rfl

end SECOQCOutput

/-- A step (2) SECOQC message `(Λ, r, T)` transmitted along a path (`fig:protocol_secowc`,
`main.tex:1204-1228`). -/
@[ext]
structure SECOQCMessage (Tag : Type*) (m msgLen : ℕ) where
  /-- Parity-check matrix `Λ ∈ {0, 1}^{m × msgLen}`. -/
  parityMatrix : Matrix (Fin m) (Fin msgLen) (ZMod 2)
  /-- Parity bits `r = Λ s ∈ {0, 1}^m`. -/
  parityBits : Fin m → ZMod 2
  /-- Authentication tag `T`. -/
  tag : Tag

/-- Wegman–Carter MAC tag `T = f_{κ₁}(Λ, r) + κ₂` (`eq:wcmac`, `main.tex:1254-1256`), where `+`
denotes group addition (bitwise XOR `⊕` on bitstrings over `ZMod 2`). -/
@[expose] def wegmanCarterMAC {KeyIdx Tag : Type*} [Add Tag] {m msgLen : ℕ}
    (hashFamily : KeyIdx → Matrix (Fin m) (Fin msgLen) (ZMod 2) × (Fin m → ZMod 2) → Tag)
    (κ₁ : KeyIdx) (κ₂ : Tag)
    (Λ : Matrix (Fin m) (Fin msgLen) (ZMod 2)) (r : Fin m → ZMod 2) : Tag :=
  hashFamily κ₁ (Λ, r) + κ₂

/-- Alice's honest step (2) message `(Λ, Λ s, MAC_κ(Λ ‖ r))` (`fig:protocol_secowc`,
`main.tex:1203-1206`). -/
@[expose] def secoqcAliceMessage {KeyIdx Tag Pad3 : Type*} [Add Tag] {m msgLen : ℕ}
    (hashFamily : KeyIdx → Matrix (Fin m) (Fin msgLen) (ZMod 2) × (Fin m → ZMod 2) → Tag)
    (S : SECOQCOutput KeyIdx Tag Pad3 msgLen)
    (Λ : Matrix (Fin m) (Fin msgLen) (ZMod 2)) : SECOQCMessage Tag m msgLen :=
  let r := Λ.mulVec S.secret
  ⟨Λ, r, wegmanCarterMAC hashFamily S.κ₁ S.κ₂ Λ r⟩

/-- Bob's verification check on a single path (`fig:protocol_secowc`, `main.tex:1214-1218`):
Bob accepts path message `(Λ_i, r_i, T_i)` with his recovered output `S'` iff `Λ_i s' = r_i` and
`T_i = MAC_{κ'}(Λ_i ‖ r_i)`. -/
@[expose] def secoqcBobAcceptsPath {KeyIdx Tag Pad3 : Type*} [Add Tag] {m msgLen : ℕ}
    (hashFamily : KeyIdx → Matrix (Fin m) (Fin msgLen) (ZMod 2) × (Fin m → ZMod 2) → Tag)
    (S' : SECOQCOutput KeyIdx Tag Pad3 msgLen)
    (msg : SECOQCMessage Tag m msgLen) : Prop :=
  msg.parityMatrix.mulVec S'.secret = msg.parityBits ∧
    msg.tag = wegmanCarterMAC hashFamily S'.κ₁ S'.κ₂ msg.parityMatrix msg.parityBits

/-- Step (1) adversarial share manipulation on corrupted path `k` (`main.tex:1260-1268`):
adds shift `Δ₂` to the `κ₂`-component of share `k` and leaves all other shares unchanged. -/
@[expose] def secoqcAttackShares {KeyIdx Tag Pad3 : Type*}
    [AddCommGroup KeyIdx] [AddCommGroup Tag] [AddCommGroup Pad3] {n msgLen : ℕ}
    (shares : Fin n → SECOQCOutput KeyIdx Tag Pad3 msgLen) (k : Fin n) (Δ₂ : Tag) :
    Fin n → SECOQCOutput KeyIdx Tag Pad3 msgLen :=
  Function.update shares k (shares k + ⟨0, Δ₂, 0, 0⟩)

/-- Step (2) adversarial message delivery (`main.tex:1274-1281`): on corrupted path `k`, adds `Δ₂`
to Alice's tag `T`; on all other paths `i ≠ k`, forwards Alice's message unmodified. -/
@[expose] def secoqcAttackDelivered {Tag : Type*} [Add Tag] {n m msgLen : ℕ}
    (aliceMsg : SECOQCMessage Tag m msgLen) (k : Fin n) (Δ₂ : Tag) (i : Fin n) :
    SECOQCMessage Tag m msgLen :=
  if i = k then
    ⟨aliceMsg.parityMatrix, aliceMsg.parityBits, aliceMsg.tag + Δ₂⟩
  else
    aliceMsg

/-- Bob's recovered output after the step (1) share shift (`main.tex:1269-1271`):
if Alice's additive shares sum to `S`, then Bob's recovered output is `S + (0, Δ₂, 0, 0)`. -/
theorem secoqc_attack_recovered_output {KeyIdx Tag Pad3 : Type*}
    [AddCommGroup KeyIdx] [AddCommGroup Tag] [AddCommGroup Pad3] {n msgLen : ℕ}
    (shares : Fin n → SECOQCOutput KeyIdx Tag Pad3 msgLen) (k : Fin n) (Δ₂ : Tag) :
    ∑ i : Fin n, secoqcAttackShares shares k Δ₂ i =
      (∑ i : Fin n, shares i) + ⟨0, Δ₂, 0, 0⟩ := by
  unfold secoqcAttackShares
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ shares (Finset.mem_univ k)]
  have herase : ∑ i ∈ Finset.univ.erase k, Function.update shares k (shares k + ⟨0, Δ₂, 0, 0⟩) i =
      ∑ i ∈ Finset.univ.erase k, shares i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Function.update_self, herase]
  abel

/-- **Appendix A SECOQC identification attack (corrupted path accepted)** (`main.tex:1282-1288`):
after shifting the `κ₂` share and step (2) tag on corrupted path `k` by `Δ₂`, Bob accepts the
corrupted path `k` as honest (and therefore accepts the protocol run). -/
theorem secoqc_attack_corrupted_path_accepted {KeyIdx Tag Pad3 : Type*}
    [AddCommGroup KeyIdx] [AddCommGroup Tag] [AddCommGroup Pad3] {n m msgLen : ℕ}
    (hashFamily : KeyIdx → Matrix (Fin m) (Fin msgLen) (ZMod 2) × (Fin m → ZMod 2) → Tag)
    (shares : Fin n → SECOQCOutput KeyIdx Tag Pad3 msgLen)
    (Λ : Matrix (Fin m) (Fin msgLen) (ZMod 2)) (k : Fin n) (Δ₂ : Tag) :
    let S := ∑ i : Fin n, shares i
    let S' := ∑ i : Fin n, secoqcAttackShares shares k Δ₂ i
    let delivered := secoqcAttackDelivered (secoqcAliceMessage hashFamily S Λ) k Δ₂
    secoqcBobAcceptsPath hashFamily S' (delivered k) ∧
      ∃ i : Fin n, secoqcBobAcceptsPath hashFamily S' (delivered i) := by
  intro S S' delivered
  have hS' : S' = S + ⟨0, Δ₂, 0, 0⟩ := secoqc_attack_recovered_output shares k Δ₂
  have hacc : secoqcBobAcceptsPath hashFamily S' (delivered k) := by
    simp only [delivered, secoqcAttackDelivered, ↓reduceIte, secoqcBobAcceptsPath,
      secoqcAliceMessage, wegmanCarterMAC, hS', SECOQCOutput.add_secret, SECOQCOutput.add_κ₁,
      SECOQCOutput.add_κ₂, add_zero, true_and]
    exact add_assoc _ _ _
  exact ⟨hacc, k, hacc⟩

/-- **Appendix A SECOQC identification attack (honest paths misidentified as dishonest)**
(`main.tex:1289-1290`): whenever the shift `Δ₂` is nonzero, Bob rejects every honest path
`i ≠ k`, wrongly concluding that every honest path is dishonest. -/
theorem secoqc_attack_honest_path_rejected {KeyIdx Tag Pad3 : Type*}
    [AddCommGroup KeyIdx] [AddCommGroup Tag] [AddCommGroup Pad3] {n m msgLen : ℕ}
    (hashFamily : KeyIdx → Matrix (Fin m) (Fin msgLen) (ZMod 2) × (Fin m → ZMod 2) → Tag)
    (shares : Fin n → SECOQCOutput KeyIdx Tag Pad3 msgLen)
    (Λ : Matrix (Fin m) (Fin msgLen) (ZMod 2)) (k : Fin n) {Δ₂ : Tag} (hΔ : Δ₂ ≠ 0)
    {i : Fin n} (hi : i ≠ k) :
    let S := ∑ j : Fin n, shares j
    let S' := ∑ j : Fin n, secoqcAttackShares shares k Δ₂ j
    let delivered := secoqcAttackDelivered (secoqcAliceMessage hashFamily S Λ) k Δ₂
    ¬ secoqcBobAcceptsPath hashFamily S' (delivered i) := by
  intro S S' delivered hacc
  have hS' : S' = S + ⟨0, Δ₂, 0, 0⟩ := secoqc_attack_recovered_output shares k Δ₂
  have htag := hacc.2
  simp only [delivered, secoqcAttackDelivered, hi, ↓reduceIte, secoqcAliceMessage,
    wegmanCarterMAC, hS', SECOQCOutput.add_κ₁, SECOQCOutput.add_κ₂, add_zero] at htag
  have hzero : Δ₂ = 0 := by
    have h1 : hashFamily S.κ₁ (Λ, Λ.mulVec S.secret) + S.κ₂ + 0 =
        hashFamily S.κ₁ (Λ, Λ.mulVec S.secret) + S.κ₂ + Δ₂ := by
      rw [add_zero, add_assoc]
      exact htag
    exact (add_left_cancel h1).symm
  exact hΔ hzero

/-- Non-degenerate intended-domain witness for the Appendix A SECOQC attack over `ZMod 2`
bitstrings with `n = 3` paths: corrupting path `2` with a nonzero 2-bit shift causes Bob to accept
path `2` and misidentify both honest paths `0` and `1` as dishonest. -/
theorem secoqc_attack_witness :
    let hashFamily : (Fin 2 → ZMod 2) →
        Matrix (Fin 2) (Fin 3) (ZMod 2) × (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) :=
      fun κ₁ (_, r) j ↦ κ₁ j * r j
    let shares : Fin 3 → SECOQCOutput (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) 3 :=
      fun _ ↦ ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1⟩
    let Λ : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
    let Δ₂ : Fin 2 → ZMod 2 := fun _ ↦ 1
    let S := ∑ j : Fin 3, shares j
    let S' := ∑ j : Fin 3, secoqcAttackShares shares ⟨2, by decide⟩ Δ₂ j
    let delivered := secoqcAttackDelivered (secoqcAliceMessage hashFamily S Λ) ⟨2, by decide⟩ Δ₂
    secoqcBobAcceptsPath hashFamily S' (delivered (⟨2, by decide⟩ : Fin 3)) ∧
      ¬ secoqcBobAcceptsPath hashFamily S' (delivered (⟨0, by decide⟩ : Fin 3)) ∧
      ¬ secoqcBobAcceptsPath hashFamily S' (delivered (⟨1, by decide⟩ : Fin 3)) := by
  intro hashFamily shares Λ Δ₂ S S' delivered
  have hΔ : Δ₂ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    exact (by decide : (1 : ZMod 2) ≠ 0) h0
  refine ⟨(secoqc_attack_corrupted_path_accepted hashFamily shares Λ ⟨2, by decide⟩ Δ₂).1,
    secoqc_attack_honest_path_rejected hashFamily shares Λ ⟨2, by decide⟩ hΔ
      (i := ⟨0, by decide⟩) (by decide),
    secoqc_attack_honest_path_rejected hashFamily shares Λ ⟨2, by decide⟩ hΔ
      (i := ⟨1, by decide⟩) (by decide)⟩

end Papers.arxiv_2602_00069
