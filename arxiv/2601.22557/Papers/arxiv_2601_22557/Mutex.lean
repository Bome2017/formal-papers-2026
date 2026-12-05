module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Du, William Mansky, Paolo G. Giarrusso,
   Gregory Malecha, "Recursive Mutexes in Separation Logic", arXiv:2601.22557,
   https://arxiv.org/abs/2601.22557. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22557.Semantics

/-!
# Standard and Recursive Mutex Specifications (Sections 2 and 4)

This module implements and verifies both standard non-recursive mutexes and recursive mutexes
in our concurrent separation logic, formalizing Section 2 and the logically atomic derivation
described in the Abstract and Section 4 of `arXiv:2601.22557` ("Recursive Mutexes in Separation
Logic").

## Main definitions

* `mutexNew`, `mutexLock`, `mutexUnlock`, `isLock`, `lockHolds`, `mutexInv`: Standard
  non-recursive mutex implementation and assertions (Section 2, lines 795–800).
* `rmutexNew`, `rmutexLock`, `rmutexUnlock`: Realistic CAS-based recursive mutex implementation
  using `getTid`, `load`, `cas`, and `loop`.
* `RMutexLockRel`, `RMutexUnlockRel`: Atomic transition relations for the logically atomic
  recursive mutex specifications (Abstract, Section 4).
* `isRMutex`, `held`, `holds`, `rmutexInv`, `rmutexAuth`, `rmutexZeroPool`: Recursive mutex
  assertions and lock invariant (Section 2, lines 801–834).

## Main results

* `mutexLock_atomic_spec`, `mutexUnlock_atomic_spec`, `mutexNew_spec`, `mutexLock_spec`,
  `mutexUnlock_spec`, `isLock_split`, `lockHolds_exclusive`: Standard mutex specifications.
* `rmutexLock_atomic_spec`, `rmutexUnlock_atomic_spec`: Logically atomic specifications for
  `rmutexLock` and `rmutexUnlock` (Section 4).
* `holds_mutex`: Mutual exclusion `holds γ t₁ n₁ P ∗ holds γ t₂ n₂ P ⊢ ⌜n₁ = 0 ∨ n₂ = 0⌝`
  (Section 2, line 809).
* `holds_exclusive`: Per-thread uniqueness `holds γ t n₁ P ∗ holds γ t n₂ P ⊢ ⌜False⌝`
  (Section 2, line 812).
* `rmutexLock_held_zero_spec`, `rmutexLock_held_pos_spec`, `rmutexUnlock_held_one_spec`,
  `rmutexUnlock_held_succ_spec`: Primitive retainer-based acquire/release specifications derived
  from the logically atomic specifications, showing reentrant operations preserve borrowed state.
* `rmutexLock_spec`, `rmutexUnlock_spec`: Uniform invariant-style acquire/release specifications
  derived from the primitive retainer specifications (Section 2, lines 815–823).
* `holds_borrow`: Borrowing/unborrowing bi-entailment for `n > 0` (Section 2, lines 826–830).
* `rmutexNew_spec`, `rmutexZeroPool_split`: Dynamic recursive mutex allocation and thread token
  extraction.
-/

public section

namespace Papers.arxiv_2601_22557

/-! ### Part 1: Standard Non-Recursive Mutex (Section 2, lines 795–800) -/

/-- Allocate a new unlocked standard non-recursive mutex. -/
def mutexNew : Cmd :=
  .alloc (.bool false)

/-- Acquire a standard non-recursive mutex via a CAS spin loop. -/
def mutexLock (ℓ : Loc) : Cmd :=
  .loop (.cas ℓ (.bool false) (.bool true))

/-- Release a standard non-recursive mutex. -/
def mutexUnlock (ℓ : Loc) : Cmd :=
  .store ℓ (.bool false)

/-- Logically atomic specification for acquiring a standard non-recursive mutex. -/
theorem mutexLock_atomic_spec (t : ThreadId) (ℓ : Loc) (Q : IProp) :
    HoareUnit t
      (AtomicUpdate ℓ (fun v ↦ ∃ b, v = .bool b)
        (fun x y ↦ x = .bool false ∧ y = .bool true) (fun _ _ ↦ Q))
      (mutexLock ℓ) Q := by
  exact Hoare.loop (Hoare.cas_atomic t ℓ (.bool false) (.bool true)
    (fun v ↦ ∃ b, v = .bool b) (fun x y ↦ x = .bool false ∧ y = .bool true)
    (fun _ _ ↦ Q) ⟨rfl, rfl⟩)

/-- Logically atomic specification for releasing a standard non-recursive mutex. -/
theorem mutexUnlock_atomic_spec (t : ThreadId) (ℓ : Loc) (Q : IProp) :
    HoareUnit t
      (AtomicUpdate ℓ (fun v ↦ v = .bool true)
        (fun x y ↦ x = .bool true ∧ y = .bool false) (fun _ _ ↦ Q))
      (mutexUnlock ℓ) Q := by
  exact Hoare.store_atomic t ℓ (.bool false) (fun v ↦ v = .bool true)
    (fun x y ↦ x = .bool true ∧ y = .bool false) Q (fun _ hx ↦ ⟨hx, rfl⟩)

/-- Authoritative ghost state assertion for a standard non-recursive mutex. -/
def mutexAuth (γ : GName) (b : Bool) : IProp :=
  IProp.ownRes (Resource.singletonMutexState γ (MutexTokenRA.auth b))

/-- Exclusive `holds` token for a standard non-recursive mutex. -/
def lockHolds (γ : GName) : IProp :=
  IProp.ownRes (Resource.singletonMutexState γ MutexTokenRA.token)

/-- Internal lock invariant tying physical mutex cell `ℓ`, ghost state `γ`, and protected
    resource `P`. -/
def mutexInv (ℓ : Loc) (γ : GName) (P : IProp) : IProp :=
  IProp.or
    (IProp.sep (IProp.pointsTo ℓ 1 (.bool false)) (IProp.sep (mutexAuth γ false) P))
    (IProp.sep (IProp.pointsTo ℓ 1 (.bool true)) (mutexAuth γ true))

/-- Fractional handle `ℓ ↦_q lock(P)` for a standard non-recursive mutex. -/
def isLock (ℓ : Loc) (γ : GName) (q : PosRat) (P : IProp) : IProp :=
  IProp.sep (IProp.knowInv γ (mutexInv ℓ γ P))
    (IProp.ownRes (Resource.singletonMutexHandle γ q ℓ))

/-- Fractional splitting and combining for `isLock`. -/
theorem isLock_split (ℓ : Loc) (γ : GName) (q₁ q₂ : PosRat) (P : IProp) :
    BiEntails (isLock ℓ γ (q₁ + q₂) P) (IProp.sep (isLock ℓ γ q₁ P) (isLock ℓ γ q₂ P)) := by
  refine BiEntails.mk ?_ ?_
  · refine Entails.mk fun n w r hwf hv hr ↦ ?_
    rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r₁, r₂, rfl, hinv, hown⟩
    have hdup := (IProp.knowInv_dup γ (mutexInv ℓ γ P)).mp.apply hwf (URA.valid_of_mul_left hv) hinv
    rcases (IProp.holds_sep _ _ _ _ _).mp hdup with ⟨i₁, i₂, rfl, hi₁, hi₂⟩
    rw [Resource.singletonMutexHandle_add] at hown
    have hsp := (IProp.ownRes_mul _ _).mp.apply hwf (URA.valid_of_mul_right hv) hown
    rcases (IProp.holds_sep _ _ _ _ _).mp hsp with ⟨h₁, h₂, rfl, hh₁, hh₂⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨i₁ * h₁, i₂ * h₂, ?_,
      (IProp.holds_sep _ _ _ _ _).mpr ⟨i₁, h₁, rfl, hi₁, hh₁⟩,
      (IProp.holds_sep _ _ _ _ _).mpr ⟨i₂, h₂, rfl, hi₂, hh₂⟩⟩
    rw [mul_assoc, ← mul_assoc i₂ h₁ h₂, mul_comm i₂ h₁, mul_assoc h₁ i₂ h₂, ← mul_assoc]
  · refine Entails.mk fun n w r _ hv hr ↦ ?_
    rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r₁, r₂, rfl, h1, h2⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp h1 with ⟨i₁, h₁, rfl, hi₁, hh₁⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp h2 with ⟨i₂, h₂, rfl, _, hh₂⟩
    have hv_i : URA.Valid (i₁ * i₂) := by
      have heq : i₁ * h₁ * (i₂ * h₂) = i₁ * i₂ * (h₁ * h₂) := by ac_rfl
      rw [heq] at hv
      exact URA.valid_of_mul_left hv
    rcases (IProp.holds_ownRes _ _ _ _).mp hh₁ with ⟨s₁, rfl⟩
    rcases (IProp.holds_ownRes _ _ _ _).mp hh₂ with ⟨s₂, rfl⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨i₁ * i₂,
      Resource.singletonMutexHandle γ (q₁ + q₂) ℓ * (s₁ * s₂), ?_, ?_,
      (IProp.holds_ownRes _ _ _ _).mpr ⟨s₁ * s₂, rfl⟩⟩
    · rw [Resource.singletonMutexHandle_add]
      ac_rfl
    · exact (IProp.knowInv γ (mutexInv ℓ γ P)).res_mono w hv_i hi₁

/-- Exclusivity of the standard mutex `lockHolds` token. -/
theorem lockHolds_exclusive (γ : GName) :
    Entails (IProp.sep (lockHolds γ) (lockHolds γ)) (IProp.pure False) := by
  refine Entails.mk fun n w r _ hv hr ↦ ?_
  rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r₁, r₂, rfl, h1, h2⟩
  rcases (IProp.holds_ownRes _ _ _ _).mp h1 with ⟨s₁, rfl⟩
  rcases (IProp.holds_ownRes _ _ _ _).mp h2 with ⟨s₂, rfl⟩
  have hγ := Resource.valid_mutexState hv γ
  have hsub : URA.Valid (MutexTokenRA.token * MutexTokenRA.token) := by
    have hrearr :
        (Resource.singletonMutexState γ MutexTokenRA.token * s₁ *
          (Resource.singletonMutexState γ MutexTokenRA.token * s₂)).mutexState γ =
          (MutexTokenRA.token * MutexTokenRA.token) * (s₁.mutexState γ * s₂.mutexState γ) := by
      simp only [Resource.mutexState_mul, Resource.mutexState_singletonMutexState, ↓reduceIte]
      ac_rfl
    rw [hrearr] at hγ
    exact URA.valid_of_mul_left hγ
  exact (IProp.holds_pure False n w _).mpr (MutexTokenRA.not_valid_token_mul_token hsub)

/-- Creating a standard non-recursive mutex protecting invariant `P`. -/
theorem mutexNew_spec (t : ThreadId) (P : IProp) :
    Hoare t P mutexNew
      (fun v ↦ IProp.ex fun ℓ ↦ IProp.ex fun γ ↦
        IProp.sep (IProp.pure (v = .loc ℓ)) (isLock ℓ γ 1 P)) := by
  have halloc := Hoare.frame (Hoare.alloc t (.bool false)) P
  refine Hoare.conseq_vs (ViewShift.of_entails (IProp.emp_sep P).mpr) halloc fun v ↦ ?_
  refine ViewShift.mk fun n w active r r_f r_inv hwf hvw hv hr ↦ ?_
  rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r₁, r_P, rfl, hex, hP⟩
  rcases (IProp.holds_ex _ _ _ _).mp hex with ⟨ℓ, hsep⟩
  rcases (IProp.holds_sep _ _ _ _ _).mp hsep with ⟨r_eq, r_pt, rfl, hveq, hpt⟩
  have hveq' : v = .loc ℓ := (IProp.holds_pure _ _ _ _).mp hveq
  obtain ⟨γ, hγnot, _, _, hmh1, hms1⟩ :=
    Resource.exists_fresh_gname (active : Set GName) active.finite_toSet
      (r_eq * r_pt * r_P * r_f * r_inv) hv
  have hγmem : γ ∉ active := hγnot
  have hv_fresh := Resource.valid_alloc_mutex_fresh (ℓ := ℓ) hv hmh1 hms1
  let r_h := Resource.singletonMutexHandle γ 1 ℓ
  let r_a := Resource.singletonMutexState γ (MutexTokenRA.auth false)
  have hinv_holds : (mutexInv ℓ γ P).holds n (worldTruncOne w) (r_pt * (r_a * r_P)) := by
    refine (IProp.holds_or _ _ _ _ _).mpr (Or.inl ?_)
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_pt, r_a * r_P, rfl,
      (IProp.pointsTo ℓ 1 (.bool false)).step_mono w r_pt hpt, ?_⟩
    exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_a, r_P, rfl,
      IProp.holds_ownRes_self _ _ _, P.step_mono w r_P hP⟩
  rcases ValidWorld.allocInv (mutexInv ℓ γ P) hwf hvw hγmem hinv_holds with
    ⟨hext, hwf', hγw', hvw'⟩
  refine ⟨insert γ active, worldExtend w γ (mutexInv ℓ γ P), r_eq * r_h,
    (r_pt * (r_a * r_P)) * r_inv, hext, hwf', hvw', ?_, ?_, ?_⟩
  · have hrearr : r_eq * r_h * r_f * (r_pt * (r_a * r_P) * r_inv) =
        (r_h * r_a) * (r_eq * r_pt * r_P * r_f * r_inv) := by ac_rfl
    rw [hrearr]
    exact hv_fresh
  · funext ℓ'
    simp only [Resource.heap_mul, r_h, r_a, Resource.heap_singletonMutexHandle,
      Resource.heap_singletonMutexState, FracAgree.empty_mul, FracAgree.mul_empty]
    ac_rfl
  · refine (IProp.holds_ex _ _ _ _).mpr ⟨ℓ, (IProp.holds_ex _ _ _ _).mpr ⟨γ, ?_⟩⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_eq, r_h, rfl,
      (IProp.holds_pure _ _ _ _).mpr hveq', ?_⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨1, r_h, (one_mul r_h).symm,
      (IProp.holds_knowInv_succ _ _ _ _ _).mpr hγw', IProp.holds_ownRes_self _ _ _⟩

/-- Standard mutex lock specification (Section 2, line 797), derived from `mutexLock_atomic_spec`
    and `mutexInv`:
    `{ℓ ↦_q lock(P)} lock(ℓ) {ℓ ↦_q lock(P) ∗ holds(γ) ∗ P}_t`. -/
theorem mutexLock_spec (t : ThreadId) (ℓ : Loc) (γ : GName) (q : PosRat) (P : IProp) :
    HoareUnit t (isLock ℓ γ q P) (mutexLock ℓ)
      (IProp.sep (isLock ℓ γ q P) (IProp.sep (lockHolds γ) P)) := by
  refine Hoare.conseq ?_ (mutexLock_atomic_spec t ℓ
    (IProp.sep (isLock ℓ γ q P) (IProp.sep (lockHolds γ) P))) (fun _ ↦ Entails.refl _)
  refine Entails.mk fun n w r hwf _ hlock ↦ ?_
  induction n with
  | zero => exact AtomicUpdate.holds_zero w r
  | succ m ih =>
    refine AtomicUpdate.holds_succ_mk
      (ih (worldTruncOne w) hwf.truncOne ((isLock ℓ γ q P).step_mono w r hlock)) ?_
    intro w₀ act r_f r_inv hext hwf₀ hvw hv
    have hlock₀ := (isLock ℓ γ q P).world_mono r hext hlock
    rcases (IProp.holds_sep _ _ _ _ _).mp hlock₀ with ⟨r_k, r_h, hrr, hk, hh⟩
    have hγw : w₀ γ = some (predOfIProp (mutexInv ℓ γ P) m) :=
      (IProp.holds_knowInv_succ _ _ m w₀ r_k).mp hk
    rcases ValidWorld.openInv hvw hγw with ⟨r_γ, r_inv_rest, hinv_split, hinv_sat, hclose⟩
    rw [predHead_predOfIProp] at hinv_sat
    rcases (IProp.holds_or _ _ _ _ _).mp hinv_sat with hfree | hbusy
    · rcases (IProp.holds_sep _ _ _ _ _).mp hfree with ⟨r_pt, r_ap, rfl, hpt, hap⟩
      rcases (IProp.holds_pointsTo _ _ _ _ _ _).mp hpt with ⟨s_pt, rfl⟩
      rcases (IProp.holds_sep _ _ _ _ _).mp hap with ⟨r_a, r_P, rfl, ha, hP⟩
      rcases (IProp.holds_ownRes _ _ _ _).mp ha with ⟨s_a, rfl⟩
      refine ⟨.bool false, r * (s_pt * (Resource.singletonMutexState γ (MutexTokenRA.auth false) *
        s_a * r_P) * r_inv_rest), ⟨false, rfl⟩, ?_, ?_⟩
      · rw [hinv_split]; ac_rfl
      · rintro y ⟨_, rfl⟩
        let r_a' := Resource.singletonMutexState γ (MutexTokenRA.auth true)
        let r_tok := Resource.singletonMutexState γ MutexTokenRA.token
        have hfpu := Resource.fpu_mutexState γ MutexTokenRA.fpu_acquire
        have hv_pre : URA.Valid (Resource.singletonMutexState γ (MutexTokenRA.auth false) *
            (Resource.singletonHeap ℓ 1 (.bool false) * s_pt * s_a * r_P * r * r_f *
              r_inv_rest)) := by
          have heq : Resource.singletonMutexState γ (MutexTokenRA.auth false) *
              (Resource.singletonHeap ℓ 1 (.bool false) * s_pt * s_a * r_P * r * r_f *
                r_inv_rest) =
              r * r_f * r_inv := by
            rw [hinv_split]; ac_rfl
          rwa [heq]
        have hv_ghost := hfpu.apply hv_pre
        have hv_heap : URA.Valid (Resource.singletonHeap ℓ 1 (.bool true) *
            (Resource.singletonMutexState γ (MutexTokenRA.auth true * MutexTokenRA.token) *
              s_pt * s_a * r_P * r * r_f * r_inv_rest)) := by
          refine (Resource.fpu_heap ℓ (.bool false) (.bool true)).apply ?_
          have heq : Resource.singletonHeap ℓ 1 (.bool false) *
              (Resource.singletonMutexState γ (MutexTokenRA.auth true * MutexTokenRA.token) *
                s_pt * s_a * r_P * r * r_f * r_inv_rest) =
              Resource.singletonMutexState γ (MutexTokenRA.auth true * MutexTokenRA.token) *
                (Resource.singletonHeap ℓ 1 (.bool false) * s_pt * s_a * r_P * r * r_f *
                  r_inv_rest) := by ac_rfl
          rwa [heq]
        rw [Resource.singletonMutexState_mul] at hv_heap
        let r_γ' := (Resource.singletonHeap ℓ 1 (.bool true) * s_pt) * (r_a' * s_a)
        have hγ'_sat : (mutexInv ℓ γ P).holds m (worldTruncOne w₀) r_γ' := by
          refine (IProp.holds_or _ _ _ _ _).mpr (Or.inr ?_)
          exact (IProp.holds_sep _ _ _ _ _).mpr ⟨Resource.singletonHeap ℓ 1 (.bool true) * s_pt,
            r_a' * s_a, rfl, (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨s_pt, rfl⟩,
            (IProp.holds_ownRes _ _ _ _).mpr ⟨s_a, rfl⟩⟩
        have hvw' := hclose r_γ' (by rw [predHead_predOfIProp]; exact hγ'_sat)
        refine ⟨act, w₀, r * (r_tok * r_P), r_γ' * r_inv_rest,
          WorldExt.refl w₀, hwf₀, hvw', ?_, ?_, ?_⟩
        · have heq : r * (r_tok * r_P) * r_f * (r_γ' * r_inv_rest) =
              Resource.singletonHeap ℓ 1 (.bool true) *
                (r_a' * r_tok * s_pt * s_a * r_P * r * r_f * r_inv_rest) := by
            simp only [r_γ']; ac_rfl
          rwa [heq]
        · funext ℓ'
          simp only [Resource.heap_mul, r_γ', r_a', r_tok, Resource.heap_singletonMutexState,
            FracAgree.empty_mul]
          ac_rfl
        · refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r, r_tok * r_P, rfl,
            (isLock ℓ γ q P).step_mono w₀ r hlock₀, ?_⟩
          exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_tok, r_P, rfl,
            IProp.holds_ownRes_self _ _ _, hP⟩
    · rcases (IProp.holds_sep _ _ _ _ _).mp hbusy with ⟨r_pt, r_a, rfl, hpt, _⟩
      rcases (IProp.holds_pointsTo _ _ _ _ _ _).mp hpt with ⟨s_pt, rfl⟩
      refine ⟨.bool true, r * (s_pt * r_a * r_inv_rest), ⟨true, rfl⟩, ?_, ?_⟩
      · rw [hinv_split]; ac_rfl
      · rintro _ ⟨hbad, _⟩; cases hbad

/-- Standard mutex unlock specification (Section 2, line 799), derived from
    `mutexUnlock_atomic_spec` and `mutexInv`:
    `{ℓ ↦_q lock(P) ∗ holds(γ) ∗ P} unlock(ℓ) {ℓ ↦_q lock(P)}_t`. -/
theorem mutexUnlock_spec (t : ThreadId) (ℓ : Loc) (γ : GName) (q : PosRat) (P : IProp) :
    HoareUnit t (IProp.sep (isLock ℓ γ q P) (IProp.sep (lockHolds γ) P))
      (mutexUnlock ℓ) (isLock ℓ γ q P) := by
  refine Hoare.conseq ?_ (mutexUnlock_atomic_spec t ℓ (isLock ℓ γ q P)) (fun _ ↦ Entails.refl _)
  refine Entails.mk fun n w r hwf _ hpre ↦ ?_
  induction n with
  | zero => exact AtomicUpdate.holds_zero w r
  | succ m ih =>
    refine AtomicUpdate.holds_succ_mk (ih (worldTruncOne w) hwf.truncOne
      ((IProp.sep (isLock ℓ γ q P) (IProp.sep (lockHolds γ) P)).step_mono w r hpre)) ?_
    intro w₀ act r_f r_inv hext hwf₀ hvw hv
    have hpre₀ := (IProp.sep (isLock ℓ γ q P) (IProp.sep (lockHolds γ) P)).world_mono r hext hpre
    rcases (IProp.holds_sep _ _ _ _ _).mp hpre₀ with ⟨r_lock, r_hp, rfl, hlock, hhp⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hlock with ⟨r_k, r_h, hrl, hk, hh⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hhp with ⟨r_tok, r_P, rfl, htok, hP⟩
    rcases (IProp.holds_ownRes _ _ _ _).mp htok with ⟨s_tok, rfl⟩
    have hγw : w₀ γ = some (predOfIProp (mutexInv ℓ γ P) m) :=
      (IProp.holds_knowInv_succ _ _ m w₀ r_k).mp hk
    rcases ValidWorld.openInv hvw hγw with ⟨r_γ, r_inv_rest, hinv_split, hinv_sat, hclose⟩
    rw [predHead_predOfIProp] at hinv_sat
    rcases (IProp.holds_or _ _ _ _ _).mp hinv_sat with hfree | hbusy
    · rcases (IProp.holds_sep _ _ _ _ _).mp hfree with ⟨r_pt, r_ap, rfl, _, hap⟩
      rcases (IProp.holds_sep _ _ _ _ _).mp hap with ⟨r_a, r_P₀, rfl, ha, _⟩
      rcases (IProp.holds_ownRes _ _ _ _).mp ha with ⟨s_a, rfl⟩
      have hγv := Resource.valid_mutexState hv γ
      have hsub : URA.Valid (MutexTokenRA.auth false * MutexTokenRA.token) := by
        have hrearr :
            (r_lock * (Resource.singletonMutexState γ MutexTokenRA.token * s_tok * r_P) *
              r_f * r_inv).mutexState γ =
              (MutexTokenRA.auth false * MutexTokenRA.token) *
                (r_lock.mutexState γ * s_tok.mutexState γ * r_P.mutexState γ * r_f.mutexState γ *
                  r_pt.mutexState γ * s_a.mutexState γ * r_P₀.mutexState γ *
                  r_inv_rest.mutexState γ) := by
          rw [hinv_split]
          simp only [Resource.mutexState_mul, Resource.mutexState_singletonMutexState, ↓reduceIte]
          ac_rfl
        rw [hrearr] at hγv
        exact URA.valid_of_mul_left hγv
      exact False.elim (by cases MutexTokenRA.auth_eq_true_of_valid_mul_token hsub)
    · rcases (IProp.holds_sep _ _ _ _ _).mp hbusy with ⟨r_pt, r_a, rfl, hpt, ha⟩
      rcases (IProp.holds_pointsTo _ _ _ _ _ _).mp hpt with ⟨s_pt, rfl⟩
      rcases (IProp.holds_ownRes _ _ _ _).mp ha with ⟨s_a, rfl⟩
      refine ⟨.bool true,
        (r_lock * (Resource.singletonMutexState γ MutexTokenRA.token * s_tok * r_P)) *
          (s_pt * (Resource.singletonMutexState γ (MutexTokenRA.auth true) * s_a) * r_inv_rest),
        rfl, ?_, ?_⟩
      · rw [hinv_split]; ac_rfl
      · rintro y ⟨_, rfl⟩
        let r_a' := Resource.singletonMutexState γ (MutexTokenRA.auth false)
        have hfpu := Resource.fpu_mutexState γ MutexTokenRA.fpu_release
        have hv_pre : URA.Valid (Resource.singletonMutexState γ
            (MutexTokenRA.auth true * MutexTokenRA.token) *
            (Resource.singletonHeap ℓ 1 (.bool true) * s_pt * s_a * s_tok * r_P * r_lock * r_f *
              r_inv_rest)) := by
          rw [Resource.singletonMutexState_mul]
          have heq : Resource.singletonMutexState γ (MutexTokenRA.auth true) *
              Resource.singletonMutexState γ MutexTokenRA.token *
              (Resource.singletonHeap ℓ 1 (.bool true) * s_pt * s_a * s_tok * r_P * r_lock * r_f *
                r_inv_rest) =
              r_lock * (Resource.singletonMutexState γ MutexTokenRA.token * s_tok * r_P) *
                r_f * r_inv := by
            rw [hinv_split]; ac_rfl
          rwa [heq]
        have hv_ghost := hfpu.apply hv_pre
        have hv_heap : URA.Valid (Resource.singletonHeap ℓ 1 (.bool false) *
            (r_a' * s_pt * s_a * s_tok * r_P * r_lock * r_f * r_inv_rest)) := by
          refine (Resource.fpu_heap ℓ (.bool true) (.bool false)).apply ?_
          have heq : Resource.singletonHeap ℓ 1 (.bool true) *
              (r_a' * s_pt * s_a * s_tok * r_P * r_lock * r_f * r_inv_rest) =
              r_a' * (Resource.singletonHeap ℓ 1 (.bool true) * s_pt * s_a * s_tok * r_P * r_lock *
                r_f * r_inv_rest) := by ac_rfl
          rwa [heq]
        let r_γ' := (Resource.singletonHeap ℓ 1 (.bool false) * s_pt) * ((r_a' * s_a) * r_P)
        have hγ'_sat : (mutexInv ℓ γ P).holds m (worldTruncOne w₀) r_γ' := by
          refine (IProp.holds_or _ _ _ _ _).mpr (Or.inl ?_)
          refine (IProp.holds_sep _ _ _ _ _).mpr ⟨Resource.singletonHeap ℓ 1 (.bool false) * s_pt,
            (r_a' * s_a) * r_P, rfl, (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨s_pt, rfl⟩, ?_⟩
          exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_a' * s_a, r_P, rfl,
            (IProp.holds_ownRes _ _ _ _).mpr ⟨s_a, rfl⟩, P.step_mono w₀ r_P hP⟩
        have hvw' := hclose r_γ' (by rw [predHead_predOfIProp]; exact hγ'_sat)
        have hv_new : URA.Valid ((r_lock * s_tok) * r_f * (r_γ' * r_inv_rest)) := by
          have heq : r_lock * s_tok * r_f * (r_γ' * r_inv_rest) =
              Resource.singletonHeap ℓ 1 (.bool false) *
                (r_a' * s_pt * s_a * s_tok * r_P * r_lock * r_f * r_inv_rest) := by
            simp only [r_γ']; ac_rfl
          rwa [heq]
        refine ⟨act, w₀, r_lock * s_tok, r_γ' * r_inv_rest,
          WorldExt.refl w₀, hwf₀, hvw', hv_new, ?_, ?_⟩
        · funext ℓ'
          simp only [Resource.heap_mul, r_γ', r_a', Resource.heap_singletonMutexState,
            FracAgree.empty_mul]
          ac_rfl
        · have hv_lt : URA.Valid (r_lock * s_tok) :=
            URA.valid_of_mul_left (URA.valid_of_mul_left hv_new)
          exact (isLock ℓ γ q P).res_mono (worldTruncOne w₀) hv_lt
            ((isLock ℓ γ q P).step_mono w₀ r_lock hlock)

/-! ### Part 2: Recursive Mutex Implementation and Logically Atomic Specs (Section 4) -/

/-- Allocate a new unlocked recursive mutex at a fresh location. -/
def rmutexNew : Cmd :=
  .alloc (.rmutex none)

/-- Recursive mutex acquire implementation: reads thread ID `t`, then loops reading `ℓ` and
    performing CAS `none → some (t, 0)` (initial acquire) or `some (t, k) → some (t, k + 1)`
    (reentrant acquire), retrying if another thread currently owns the mutex. -/
def rmutexLock (ℓ : Loc) : Cmd :=
  .letIn .getTid fun v ↦
    match v with
    | .tid t =>
      .loop <|
        .letIn (.load ℓ) fun cur ↦
          match cur with
          | .rmutex none =>
            .cas ℓ (.rmutex none) (.rmutex (some (t, 0)))
          | .rmutex (some (t', k)) =>
            if t' = t then
              .cas ℓ (.rmutex (some (t, k))) (.rmutex (some (t, k + 1)))
            else
              .ret (.bool false)
          | _ => .fail
    | _ => .fail

/-- Recursive mutex release implementation: reads thread ID `t`, then loops reading `ℓ` and
    performing CAS `some (t, 0) → none` (final release) or `some (t, k + 1) → some (t, k)`
    (reentrant release), faulting if thread `t` does not currently own the mutex. -/
def rmutexUnlock (ℓ : Loc) : Cmd :=
  .letIn .getTid fun v ↦
    match v with
    | .tid t =>
      .loop <|
        .letIn (.load ℓ) fun cur ↦
          match cur with
          | .rmutex (some (t', k)) =>
            if t' = t then
              let next := match k with
                | 0 => none
                | k' + 1 => some (t, k')
              .cas ℓ (.rmutex (some (t, k))) (.rmutex next)
            else
              .fail
          | _ => .fail
    | _ => .fail

/-- Atomic state transition relation for recursive mutex acquire by thread `t`. -/
def RMutexLockRel (t : ThreadId) (x y : Val) : Prop :=
  (x = .rmutex none ∧ y = .rmutex (some (t, 0))) ∨
  (∃ k : ℕ, x = .rmutex (some (t, k)) ∧ y = .rmutex (some (t, k + 1)))

/-- Atomic state transition relation for recursive mutex release by thread `t`. -/
def RMutexUnlockRel (t : ThreadId) (x y : Val) : Prop :=
  (x = .rmutex (some (t, 0)) ∧ y = .rmutex none) ∨
  (∃ k : ℕ, x = .rmutex (some (t, k + 1)) ∧ y = .rmutex (some (t, k)))

/-- Logically atomic specification for `rmutexLock` (Abstract, Section 4): works uniformly for
    any client postcondition `Q` supplied via an `AtomicUpdate` obeying `RMutexLockRel t`. -/
theorem rmutexLock_atomic_spec (t : ThreadId) (ℓ : Loc) (Q : IProp) :
    HoareUnit t
      (AtomicUpdate ℓ (fun v ↦ ∃ s, v = .rmutex s) (RMutexLockRel t) (fun _ _ ↦ Q))
      (rmutexLock ℓ) Q := by
  let AU := AtomicUpdate ℓ (fun v ↦ ∃ s, v = .rmutex s) (RMutexLockRel t) (fun _ _ ↦ Q)
  refine Hoare.letIn
    (Hoare.conseq (IProp.emp_sep AU).mpr (Hoare.frame (Hoare.getTid t) AU) (fun _ ↦ Entails.refl _))
    fun v ↦ ?_
  refine Hoare.pure_elim fun hv ↦ ?_
  subst hv
  refine Hoare.loop ?_
  refine Hoare.letIn (Hoare.load_atomic t ℓ _ _ _) fun cur ↦ ?_
  refine Hoare.pure_elim fun hcur ↦ ?_
  rcases hcur with ⟨s, rfl⟩
  cases s with
  | none =>
    exact Hoare.cas_atomic t ℓ (.rmutex none) (.rmutex (some (t, 0)))
      (fun v ↦ ∃ s, v = .rmutex s) (RMutexLockRel t) (fun _ _ ↦ Q) (Or.inl ⟨rfl, rfl⟩)
  | some p =>
    rcases p with ⟨t', k⟩
    by_cases hteq : t' = t
    · subst t'
      simp only [↓reduceIte]
      exact Hoare.cas_atomic t ℓ (.rmutex (some (t, k))) (.rmutex (some (t, k + 1)))
        (fun v ↦ ∃ s, v = .rmutex s) (RMutexLockRel t) (fun _ _ ↦ Q) (Or.inr ⟨k, rfl, rfl⟩)
    · simp only [hteq, ↓reduceIte]
      refine Hoare.conseq ?_ (Hoare.ret t (.bool false) _) (fun _ ↦ Entails.refl _)
      refine Entails.mk fun n w r _ _ hau ↦ ?_
      exact (IProp.holds_or _ _ _ _ _).mpr (Or.inr ((IProp.holds_sep _ _ _ _ _).mpr
        ⟨1, r, (one_mul r).symm, (IProp.holds_pure _ _ _ _).mpr rfl, hau⟩))

/-- Logically atomic specification for `rmutexUnlock` (Abstract, Section 4): given an
    `AtomicUpdate` ensuring thread `t` currently owns the mutex (`some (t, k)`) and obeying
    `RMutexUnlockRel t`, `rmutexUnlock ℓ` commits to `Q`. -/
theorem rmutexUnlock_atomic_spec (t : ThreadId) (ℓ : Loc) (Q : IProp) :
    HoareUnit t
      (AtomicUpdate ℓ (fun v ↦ ∃ k, v = .rmutex (some (t, k))) (RMutexUnlockRel t) (fun _ _ ↦ Q))
      (rmutexUnlock ℓ) Q := by
  let AU := AtomicUpdate ℓ (fun v ↦ ∃ k, v = .rmutex (some (t, k))) (RMutexUnlockRel t)
    (fun _ _ ↦ Q)
  refine Hoare.letIn
    (Hoare.conseq (IProp.emp_sep AU).mpr (Hoare.frame (Hoare.getTid t) AU) (fun _ ↦ Entails.refl _))
    fun v ↦ ?_
  refine Hoare.pure_elim fun hv ↦ ?_
  subst hv
  refine Hoare.loop ?_
  refine Hoare.letIn (Hoare.load_atomic t ℓ _ _ _) fun cur ↦ ?_
  refine Hoare.pure_elim fun hcur ↦ ?_
  rcases hcur with ⟨k, rfl⟩
  simp only [↓reduceIte]
  cases k with
  | zero =>
    exact Hoare.cas_atomic t ℓ (.rmutex (some (t, 0))) (.rmutex none)
      (fun v ↦ ∃ k, v = .rmutex (some (t, k))) (RMutexUnlockRel t) (fun _ _ ↦ Q)
      (Or.inl ⟨rfl, rfl⟩)
  | succ k' =>
    exact Hoare.cas_atomic t ℓ (.rmutex (some (t, k' + 1))) (.rmutex (some (t, k')))
      (fun v ↦ ∃ k, v = .rmutex (some (t, k))) (RMutexUnlockRel t) (fun _ _ ↦ Q)
      (Or.inr ⟨k', rfl, rfl⟩)

/-! ### Part 3: Section 2 Recursive Mutex Assertions and Invariant-Style Specs -/

/-- Authoritative ghost state assertion for recursive mutex `γ`. -/
def rmutexAuth (γ : GName) (s : Option (ThreadId × ℕ)) : IProp :=
  IProp.ownRes (Resource.singletonRMutexState γ (RMutexStateRA.authElem s))

/-- Retainer predicate `held γ t n` tracking that thread `t` has acquired mutex `γ` `n` times,
    without granting access to the lock invariant `P` (Section 2, line 828–830). -/
def held (γ : GName) (t : ThreadId) (n : ℕ) : IProp :=
  IProp.ownRes (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t n))

/-- Recursive mutex ownership predicate `holds γ t n P` (Section 2, line 804): when `n = 0`,
    thread `t` does not hold the lock (`held γ t 0`); when `n > 0`, thread `t` holds `P` together
    with `held γ t n`. -/
def holds (γ : GName) (t : ThreadId) (n : ℕ) (P : IProp) : IProp :=
  match n with
  | 0 => held γ t 0
  | _ + 1 => IProp.sep P (held γ t n)

/-- Internal recursive mutex invariant tying physical cell `ℓ`, authoritative ghost state `γ`,
    and lock invariant `P` (held inside the invariant whenever unlocked). -/
def rmutexInv (ℓ : Loc) (γ : GName) (P : IProp) : IProp :=
  IProp.or
    (IProp.sep (IProp.pointsTo ℓ 1 (.rmutex none)) (IProp.sep (rmutexAuth γ none) P))
    (IProp.ex fun p : ThreadId × ℕ ↦
      IProp.sep (IProp.pointsTo ℓ 1 (.rmutex (some p))) (rmutexAuth γ (some p)))

/-- Fractional handle `ℓ ↦_q rmutex γ P` held by threads interacting with recursive mutex `γ`
    at location `ℓ` with invariant `P` (Section 2, lines 803, 816–829). -/
def isRMutex (ℓ : Loc) (γ : GName) (q : PosRat) (P : IProp) : IProp :=
  IProp.sep (IProp.knowInv γ (rmutexInv ℓ γ P))
    (IProp.ownRes (Resource.singletonRMutexHandle γ q ℓ))

/-- Pool of initial zero-count tokens for all threads outside `S`. -/
def rmutexZeroPool (γ : GName) (S : Set ThreadId) [DecidablePred (· ∈ S)] : IProp :=
  IProp.ownRes (Resource.singletonRMutexState γ (RMutexStateRA.zeroPoolExcept S))

/-- At count `0`, `holds γ t 0 P` coincides with `held γ t 0`. -/
theorem holds_zero (γ : GName) (t : ThreadId) (P : IProp) :
    holds γ t 0 P = held γ t 0 := by
  simp [holds]

/-- At positive count `n + 1`, `holds γ t (n + 1) P` equals `P ∗ held γ t (n + 1)`. -/
theorem holds_succ (γ : GName) (t : ThreadId) (n : ℕ) (P : IProp) :
    holds γ t (n + 1) P = IProp.sep P (held γ t (n + 1)) := by
  simp [holds]

/-- Satisfaction characterization of `held`. -/
theorem holds_held (γ : GName) (t : ThreadId) (m n : ℕ) (w : World n) (r : Resource) :
    (held γ t m).holds n w r ↔
      ∃ r₀, r = Resource.singletonRMutexState γ (RMutexStateRA.fragElem t m) * r₀ :=
  IProp.holds_ownRes _ n w r

/-- Satisfaction characterization of `rmutexAuth`. -/
theorem holds_rmutexAuth (γ : GName) (s : Option (ThreadId × ℕ)) (n : ℕ) (w : World n)
    (r : Resource) :
    (rmutexAuth γ s).holds n w r ↔
      ∃ r₀, r = Resource.singletonRMutexState γ (RMutexStateRA.authElem s) * r₀ :=
  IProp.holds_ownRes _ n w r

/-- Satisfaction characterization of `rmutexZeroPool`. -/
theorem holds_rmutexZeroPool (γ : GName) (S : Set ThreadId) [DecidablePred (· ∈ S)] (n : ℕ)
    (w : World n) (r : Resource) :
    (rmutexZeroPool γ S).holds n w r ↔
      ∃ r₀, r = Resource.singletonRMutexState γ (RMutexStateRA.zeroPoolExcept S) * r₀ :=
  IProp.holds_ownRes _ n w r

/-- Satisfaction characterization of `isRMutex`. -/
theorem holds_isRMutex (ℓ : Loc) (γ : GName) (q : PosRat) (P : IProp) (n : ℕ) (w : World n)
    (r : Resource) :
    (isRMutex ℓ γ q P).holds n w r ↔
      (IProp.sep (IProp.knowInv γ (rmutexInv ℓ γ P))
        (IProp.ownRes (Resource.singletonRMutexHandle γ q ℓ))).holds n w r :=
  Iff.rfl

/-- Satisfaction characterization of `rmutexInv`. -/
theorem holds_rmutexInv (ℓ : Loc) (γ : GName) (P : IProp) (n : ℕ) (w : World n) (r : Resource) :
    (rmutexInv ℓ γ P).holds n w r ↔
      (IProp.or
        (IProp.sep (IProp.pointsTo ℓ 1 (.rmutex none)) (IProp.sep (rmutexAuth γ none) P))
        (IProp.ex fun p : ThreadId × ℕ ↦
          IProp.sep (IProp.pointsTo ℓ 1 (.rmutex (some p))) (rmutexAuth γ (some p)))).holds n w r :=
  Iff.rfl

/-- Fractional handle splitting and combining for `isRMutex` (Section 2, line 803). -/
theorem isRMutex_split (ℓ : Loc) (γ : GName) (q₁ q₂ : PosRat) (P : IProp) :
    BiEntails (isRMutex ℓ γ (q₁ + q₂) P)
      (IProp.sep (isRMutex ℓ γ q₁ P) (isRMutex ℓ γ q₂ P)) := by
  refine BiEntails.mk ?_ ?_
  · refine Entails.mk fun n w r hwf hv hr ↦ ?_
    rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r₁, r₂, rfl, hinv, hown⟩
    have hdup :=
      (IProp.knowInv_dup γ (rmutexInv ℓ γ P)).mp.apply hwf (URA.valid_of_mul_left hv) hinv
    rcases (IProp.holds_sep _ _ _ _ _).mp hdup with ⟨i₁, i₂, rfl, hi₁, hi₂⟩
    rw [Resource.singletonRMutexHandle_add] at hown
    have hsp := (IProp.ownRes_mul _ _).mp.apply hwf (URA.valid_of_mul_right hv) hown
    rcases (IProp.holds_sep _ _ _ _ _).mp hsp with ⟨h₁, h₂, rfl, hh₁, hh₂⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨i₁ * h₁, i₂ * h₂, ?_,
      (IProp.holds_sep _ _ _ _ _).mpr ⟨i₁, h₁, rfl, hi₁, hh₁⟩,
      (IProp.holds_sep _ _ _ _ _).mpr ⟨i₂, h₂, rfl, hi₂, hh₂⟩⟩
    ac_rfl
  · refine Entails.mk fun n w r _ hv hr ↦ ?_
    rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r₁, r₂, rfl, h1, h2⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp h1 with ⟨i₁, h₁, rfl, hi₁, hh₁⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp h2 with ⟨i₂, h₂, rfl, _, hh₂⟩
    have hv_i : URA.Valid (i₁ * i₂) := by
      have heq : i₁ * h₁ * (i₂ * h₂) = i₁ * i₂ * (h₁ * h₂) := by ac_rfl
      rw [heq] at hv
      exact URA.valid_of_mul_left hv
    rcases (IProp.holds_ownRes _ _ _ _).mp hh₁ with ⟨s₁, rfl⟩
    rcases (IProp.holds_ownRes _ _ _ _).mp hh₂ with ⟨s₂, rfl⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨i₁ * i₂,
      Resource.singletonRMutexHandle γ (q₁ + q₂) ℓ * (s₁ * s₂), ?_, ?_,
      (IProp.holds_ownRes _ _ _ _).mpr ⟨s₁ * s₂, rfl⟩⟩
    · rw [Resource.singletonRMutexHandle_add]; ac_rfl
    · exact (IProp.knowInv γ (rmutexInv ℓ γ P)).res_mono w hv_i hi₁

/-- Extracting the underlying `held γ t n` retainer from `holds γ t n P`. -/
theorem holds_entails_held (γ : GName) (t : ThreadId) (n : ℕ) (P : IProp) :
    Entails (holds γ t n P) (held γ t n) := by
  cases n with
  | zero => exact Entails.refl _
  | succ _ => exact IProp.sep_elim_right P (held γ t _)

/-- Per-thread uniqueness for `held`: a thread can hold at most one `held` token for mutex `γ`. -/
theorem held_exclusive (γ : GName) (t : ThreadId) (n₁ n₂ : ℕ) :
    Entails (IProp.sep (held γ t n₁) (held γ t n₂)) (IProp.pure False) := by
  refine Entails.mk fun n w r _ hv hr ↦ ?_
  rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r₁, r₂, rfl, h1, h2⟩
  rcases (IProp.holds_ownRes _ _ _ _).mp h1 with ⟨s₁, rfl⟩
  rcases (IProp.holds_ownRes _ _ _ _).mp h2 with ⟨s₂, rfl⟩
  have hγ := Resource.valid_rmutexState hv γ
  have hsub : URA.Valid (RMutexStateRA.fragElem t n₁ * RMutexStateRA.fragElem t n₂) := by
    have hrearr :
        (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t n₁) * s₁ *
          (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t n₂) * s₂)).rmutexState γ =
          (RMutexStateRA.fragElem t n₁ * RMutexStateRA.fragElem t n₂) *
            (s₁.rmutexState γ * s₂.rmutexState γ) := by
      simp only [Resource.rmutexState_mul, Resource.rmutexState_singletonRMutexState, ↓reduceIte]
      ac_rfl
    rw [hrearr] at hγ
    exact URA.valid_of_mul_left hγ
  exact (IProp.holds_pure False n w _).mpr (RMutexStateRA.valid_frag_exclusive hsub)

/-- Mutual exclusion for `held`: two compatible `held` tokens cannot both have positive count. -/
theorem held_mutex (γ : GName) (t₁ t₂ : ThreadId) (n₁ n₂ : ℕ) :
    Entails (IProp.sep (held γ t₁ n₁) (held γ t₂ n₂)) (IProp.pure (n₁ = 0 ∨ n₂ = 0)) := by
  refine Entails.mk fun n w r _ hv hr ↦ ?_
  rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r₁, r₂, rfl, h1, h2⟩
  rcases (IProp.holds_ownRes _ _ _ _).mp h1 with ⟨s₁, rfl⟩
  rcases (IProp.holds_ownRes _ _ _ _).mp h2 with ⟨s₂, rfl⟩
  have hγ := Resource.valid_rmutexState hv γ
  have hsub : URA.Valid (RMutexStateRA.fragElem t₁ n₁ * RMutexStateRA.fragElem t₂ n₂) := by
    have hrearr :
        (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t₁ n₁) * s₁ *
          (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t₂ n₂) * s₂)).rmutexState γ =
          (RMutexStateRA.fragElem t₁ n₁ * RMutexStateRA.fragElem t₂ n₂) *
            (s₁.rmutexState γ * s₂.rmutexState γ) := by
      simp only [Resource.rmutexState_mul, Resource.rmutexState_singletonRMutexState, ↓reduceIte]
      ac_rfl
    rw [hrearr] at hγ
    exact URA.valid_of_mul_left hγ
  exact (IProp.holds_pure _ n w _).mpr (RMutexStateRA.valid_frag_mutex hsub)

/-- Mutual exclusion for recursive mutexes (Section 2, line 809):
    `holds γ t₁ n₁ P ∗ holds γ t₂ n₂ P ⊢ ⌜n₁ = 0 ∨ n₂ = 0⌝`. -/
theorem holds_mutex (γ : GName) (t₁ t₂ : ThreadId) (n₁ n₂ : ℕ) (P : IProp) :
    Entails (IProp.sep (holds γ t₁ n₁ P) (holds γ t₂ n₂ P)) (IProp.pure (n₁ = 0 ∨ n₂ = 0)) :=
  (IProp.sep_mono (holds_entails_held γ t₁ n₁ P) (holds_entails_held γ t₂ n₂ P)).trans
    (held_mutex γ t₁ t₂ n₁ n₂)

/-- Per-thread uniqueness for recursive mutexes (Section 2, line 812):
    `holds γ t n₁ P ∗ holds γ t n₂ P ⊢ ⌜False⌝`. -/
theorem holds_exclusive (γ : GName) (t : ThreadId) (n₁ n₂ : ℕ) (P : IProp) :
    Entails (IProp.sep (holds γ t n₁ P) (holds γ t n₂ P)) (IProp.pure False) :=
  (IProp.sep_mono (holds_entails_held γ t n₁ P) (holds_entails_held γ t n₂ P)).trans
    (held_exclusive γ t n₁ n₂)

/-- Borrowing and unborrowing rule (Section 2, lines 826–830): whenever `n > 0`, a thread may
    freely exchange `holds γ t n P` for `P ∗ held γ t n` and back:
    `n > 0 → (ℓ ↦_q rmutex γ P ∗ holds γ t n P ⊣⊢ ℓ ↦_q rmutex γ P ∗ P ∗ held γ t n)`. -/
theorem holds_borrow (ℓ : Loc) (γ : GName) (q : PosRat) (t : ThreadId) (n : ℕ) (P : IProp)
    (hn : 0 < n) :
    BiEntails (IProp.sep (isRMutex ℓ γ q P) (holds γ t n P))
      (IProp.sep (isRMutex ℓ γ q P) (IProp.sep P (held γ t n))) := by
  cases n with
  | zero => omega
  | succ k => exact BiEntails.refl _

/-- Splitting a single thread's initial `holds γ t 0 P` out of the zero-token pool. -/
theorem rmutexZeroPool_split (γ : GName) (P : IProp) (S : Set ThreadId) [DecidablePred (· ∈ S)]
    (t : ThreadId) (ht : t ∉ S) :
    BiEntails (rmutexZeroPool γ S)
      (IProp.sep (holds γ t 0 P)
        (@rmutexZeroPool γ (insert t S)
          (fun x ↦ if h : x = t then isTrue (Or.inl h) else
            match inferInstanceAs (Decidable (x ∈ S)) with
            | isTrue hs => isTrue (Or.inr hs)
            | isFalse hs => isFalse (fun hx ↦ hx.elim h hs)))) := by
  simp only [rmutexZeroPool, holds, held, RMutexStateRA.split_zeroPool S t ht,
    Resource.singletonRMutexState_mul]
  exact IProp.ownRes_mul _ _

/-- Dynamic allocation of a new recursive mutex protecting `P`, yielding full handle
    `isRMutex ℓ γ 1 P` and the complete initial zero-token pool for all threads. -/
theorem rmutexNew_spec (t : ThreadId) (P : IProp) :
    Hoare t P rmutexNew
      (fun v ↦ IProp.ex fun ℓ ↦ IProp.ex fun γ ↦
        IProp.sep (IProp.pure (v = .loc ℓ))
          (IProp.sep (isRMutex ℓ γ 1 P)
            (@rmutexZeroPool γ ∅ (fun x ↦ isFalse (Set.notMem_empty x))))) := by
  have halloc := Hoare.frame (Hoare.alloc t (.rmutex none)) P
  refine Hoare.conseq_vs (ViewShift.of_entails (IProp.emp_sep P).mpr) halloc fun v ↦ ?_
  refine ViewShift.mk fun n w active r r_f r_inv hwf hvw hv hr ↦ ?_
  rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r₁, r_P, rfl, hex, hP⟩
  rcases (IProp.holds_ex _ _ _ _).mp hex with ⟨ℓ, hsep⟩
  rcases (IProp.holds_sep _ _ _ _ _).mp hsep with ⟨r_eq, r_pt, rfl, hveq, hpt⟩
  have hveq' : v = .loc ℓ := (IProp.holds_pure _ _ _ _).mp hveq
  obtain ⟨γ, hγnot, hrh1, hrs1, _, _⟩ :=
    Resource.exists_fresh_gname (active : Set GName) active.finite_toSet
      (r_eq * r_pt * r_P * r_f * r_inv) hv
  have hγmem : γ ∉ active := hγnot
  have hv_fresh := Resource.valid_alloc_rmutex_fresh (ℓ := ℓ) hv hrh1 hrs1
  rw [Resource.singletonRMutexState_mul] at hv_fresh
  let r_h := Resource.singletonRMutexHandle γ 1 ℓ
  let r_a := Resource.singletonRMutexState γ (RMutexStateRA.authElem none)
  let r_pool := Resource.singletonRMutexState γ RMutexStateRA.allZeroFrags
  have hinv_holds : (rmutexInv ℓ γ P).holds n (worldTruncOne w) (r_pt * (r_a * r_P)) := by
    refine (IProp.holds_or _ _ _ _ _).mpr (Or.inl ?_)
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_pt, r_a * r_P, rfl,
      (IProp.pointsTo ℓ 1 (.rmutex none)).step_mono w r_pt hpt, ?_⟩
    exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_a, r_P, rfl,
      IProp.holds_ownRes_self _ _ _, P.step_mono w r_P hP⟩
  rcases ValidWorld.allocInv (rmutexInv ℓ γ P) hwf hvw hγmem hinv_holds with
    ⟨hext, hwf', hγw', hvw'⟩
  refine ⟨insert γ active, worldExtend w γ (rmutexInv ℓ γ P), r_eq * (r_h * r_pool),
    (r_pt * (r_a * r_P)) * r_inv, hext, hwf', hvw', ?_, ?_, ?_⟩
  · have hrearr : r_eq * (r_h * r_pool) * r_f * (r_pt * (r_a * r_P) * r_inv) =
        r_h * (r_a * r_pool) * (r_eq * r_pt * r_P * r_f * r_inv) := by ac_rfl
    rw [hrearr]
    exact hv_fresh
  · funext ℓ'
    simp only [Resource.heap_mul, r_h, r_a, r_pool, Resource.heap_singletonRMutexHandle,
      Resource.heap_singletonRMutexState, FracAgree.empty_mul, FracAgree.mul_empty]
    ac_rfl
  · refine (IProp.holds_ex _ _ _ _).mpr ⟨ℓ, (IProp.holds_ex _ _ _ _).mpr ⟨γ, ?_⟩⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_eq, r_h * r_pool, rfl,
      (IProp.holds_pure _ _ _ _).mpr hveq', ?_⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_h, r_pool, rfl, ?_, ?_⟩
    · exact (IProp.holds_sep _ _ _ _ _).mpr ⟨1, r_h, (one_mul r_h).symm,
        (IProp.holds_knowInv_succ _ _ _ _ _).mpr hγw', IProp.holds_ownRes_self _ _ _⟩
    · simp only [rmutexZeroPool, ← RMutexStateRA.allZeroFrags_eq_zeroPoolExcept_empty]
      exact IProp.holds_ownRes_self _ _ _

/-- Helper: extracting `URA.Valid (authElem s * fragElem t n)` from global validity. -/
private theorem valid_rmutex_auth_frag {γ : GName} {s : Option (ThreadId × ℕ)} {t : ThreadId}
    {n : ℕ} {z : Resource}
    (hv : URA.Valid (Resource.singletonRMutexState γ (RMutexStateRA.authElem s) *
      Resource.singletonRMutexState γ (RMutexStateRA.fragElem t n) * z)) :
    URA.Valid (RMutexStateRA.authElem s * RMutexStateRA.fragElem t n) := by
  have hγ := Resource.valid_rmutexState hv γ
  simp only [Resource.rmutexState_mul, Resource.rmutexState_singletonRMutexState, ↓reduceIte] at hγ
  exact URA.valid_of_mul_left hγ

/-- Primitive acquire specification for `rmutexLock` when thread `t` does not yet hold the lock
    (`n = 0`), derived directly from `rmutexLock_atomic_spec` and `rmutexInv`. -/
theorem rmutexLock_held_zero_spec (t : ThreadId) (ℓ : Loc) (γ : GName) (q : PosRat) (P : IProp) :
    HoareUnit t (IProp.sep (isRMutex ℓ γ q P) (held γ t 0)) (rmutexLock ℓ)
      (IProp.sep (isRMutex ℓ γ q P) (IProp.sep P (held γ t 1))) := by
  refine Hoare.conseq ?_ (rmutexLock_atomic_spec t ℓ
    (IProp.sep (isRMutex ℓ γ q P) (IProp.sep P (held γ t 1)))) (fun _ ↦ Entails.refl _)
  refine Entails.mk fun k w r hwf _ hpre ↦ ?_
  induction k with
  | zero => exact AtomicUpdate.holds_zero w r
  | succ m ih =>
    refine AtomicUpdate.holds_succ_mk (ih (worldTruncOne w) hwf.truncOne
      ((IProp.sep (isRMutex ℓ γ q P) (held γ t 0)).step_mono w r hpre)) ?_
    intro w₀ act r_f r_inv hext hwf₀ hvw hv
    have hpre₀ := (IProp.sep (isRMutex ℓ γ q P) (held γ t 0)).world_mono r hext hpre
    rcases (IProp.holds_sep _ _ _ _ _).mp hpre₀ with ⟨r_rm, r_ho, rfl, hrm, hho⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hrm with ⟨r_k, r_h, _, hk, _⟩
    rcases (IProp.holds_ownRes _ _ _ _).mp hho with ⟨s_t, rfl⟩
    have hγw : w₀ γ = some (predOfIProp (rmutexInv ℓ γ P) m) :=
      (IProp.holds_knowInv_succ _ _ m w₀ r_k).mp hk
    rcases ValidWorld.openInv hvw hγw with ⟨r_γ, r_inv_rest, hinv_split, hinv_sat, hclose⟩
    rw [predHead_predOfIProp] at hinv_sat
    rcases (IProp.holds_or _ _ _ _ _).mp hinv_sat with hfree | hbusy
    · rcases (IProp.holds_sep _ _ _ _ _).mp hfree with ⟨r_pt, r_ap, rfl, hpt, hap⟩
      rcases (IProp.holds_pointsTo _ _ _ _ _ _).mp hpt with ⟨s_pt, rfl⟩
      rcases (IProp.holds_sep _ _ _ _ _).mp hap with ⟨r_a, r_P, rfl, ha, hP⟩
      rcases (IProp.holds_ownRes _ _ _ _).mp ha with ⟨s_a, rfl⟩
      refine ⟨.rmutex none,
        r_rm * (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 0) * s_t) *
          (s_pt * (Resource.singletonRMutexState γ (RMutexStateRA.authElem none) * s_a * r_P) *
            r_inv_rest), ⟨none, rfl⟩, ?_, ?_⟩
      · rw [hinv_split]; ac_rfl
      · rintro y (⟨_, rfl⟩ | ⟨k', hbad, _⟩)
        · let r_a' := Resource.singletonRMutexState γ (RMutexStateRA.authElem (some (t, 0)))
          let r_t' := Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 1)
          have hfpu := Resource.fpu_rmutexState γ (RMutexStateRA.fpu_acquire_zero t)
          have hv_pre : URA.Valid (Resource.singletonRMutexState γ
              (RMutexStateRA.authElem none * RMutexStateRA.fragElem t 0) *
              (Resource.singletonHeap ℓ 1 (.rmutex none) * s_pt * s_a * s_t * r_P * r_rm * r_f *
                r_inv_rest)) := by
            rw [Resource.singletonRMutexState_mul]
            have heq : Resource.singletonRMutexState γ (RMutexStateRA.authElem none) *
                Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 0) *
                (Resource.singletonHeap ℓ 1 (.rmutex none) * s_pt * s_a * s_t * r_P * r_rm * r_f *
                  r_inv_rest) =
                r_rm * (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 0) * s_t) *
                  r_f * r_inv := by
              rw [hinv_split]; ac_rfl
            rwa [heq]
          have hv_ghost := hfpu.apply hv_pre
          have hv_heap : URA.Valid (Resource.singletonHeap ℓ 1 (.rmutex (some (t, 0))) *
              (Resource.singletonRMutexState γ
                (RMutexStateRA.authElem (some (t, 0)) * RMutexStateRA.fragElem t 1) *
                s_pt * s_a * s_t * r_P * r_rm * r_f * r_inv_rest)) := by
            refine (Resource.fpu_heap ℓ (.rmutex none) (.rmutex (some (t, 0)))).apply ?_
            have heq : Resource.singletonHeap ℓ 1 (.rmutex none) *
                (Resource.singletonRMutexState γ
                  (RMutexStateRA.authElem (some (t, 0)) * RMutexStateRA.fragElem t 1) *
                  s_pt * s_a * s_t * r_P * r_rm * r_f * r_inv_rest) =
                Resource.singletonRMutexState γ
                  (RMutexStateRA.authElem (some (t, 0)) * RMutexStateRA.fragElem t 1) *
                  (Resource.singletonHeap ℓ 1 (.rmutex none) * s_pt * s_a * s_t * r_P * r_rm *
                    r_f * r_inv_rest) := by ac_rfl
            rwa [heq]
          rw [Resource.singletonRMutexState_mul] at hv_heap
          let r_γ' := (Resource.singletonHeap ℓ 1 (.rmutex (some (t, 0))) * s_pt) * (r_a' * s_a)
          have hγ'_sat : (rmutexInv ℓ γ P).holds m (worldTruncOne w₀) r_γ' := by
            refine (IProp.holds_or _ _ _ _ _).mpr
              (Or.inr ((IProp.holds_ex _ _ _ _).mpr ⟨(t, 0), ?_⟩))
            exact (IProp.holds_sep _ _ _ _ _).mpr
              ⟨Resource.singletonHeap ℓ 1 (.rmutex (some (t, 0))) * s_pt, r_a' * s_a, rfl,
                (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨s_pt, rfl⟩,
                (IProp.holds_ownRes _ _ _ _).mpr ⟨s_a, rfl⟩⟩
          have hvw' := hclose r_γ' (by rw [predHead_predOfIProp]; exact hγ'_sat)
          refine ⟨act, w₀, r_rm * (r_P * (r_t' * s_t)), r_γ' * r_inv_rest,
            WorldExt.refl w₀, hwf₀, hvw', ?_, ?_, ?_⟩
          · have heq : r_rm * (r_P * (r_t' * s_t)) * r_f * (r_γ' * r_inv_rest) =
                Resource.singletonHeap ℓ 1 (.rmutex (some (t, 0))) *
                  (r_a' * r_t' * s_pt * s_a * s_t * r_P * r_rm * r_f * r_inv_rest) := by
              simp only [r_γ']; ac_rfl
            rwa [heq]
          · funext ℓ'
            simp only [Resource.heap_mul, r_γ', r_a', r_t',
              Resource.heap_singletonRMutexState, FracAgree.empty_mul]
            ac_rfl
          · refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_rm, r_P * (r_t' * s_t), rfl,
              (isRMutex ℓ γ q P).step_mono w₀ r_rm hrm, ?_⟩
            exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_P, r_t' * s_t, rfl, hP,
              (IProp.holds_ownRes _ _ _ _).mpr ⟨s_t, rfl⟩⟩
        · cases hbad
    · rcases (IProp.holds_ex _ _ _ _).mp hbusy with ⟨⟨t₀, k₀⟩, hpair⟩
      rcases (IProp.holds_sep _ _ _ _ _).mp hpair with ⟨r_pt, r_a, rfl, hpt, ha⟩
      rcases (IProp.holds_pointsTo _ _ _ _ _ _).mp hpt with ⟨s_pt, rfl⟩
      rcases (IProp.holds_ownRes _ _ _ _).mp ha with ⟨s_a, rfl⟩
      refine ⟨.rmutex (some (t₀, k₀)),
        r_rm * (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 0) * s_t) *
          (s_pt * (Resource.singletonRMutexState γ (RMutexStateRA.authElem
            (some (t₀, k₀))) * s_a) * r_inv_rest), ⟨some (t₀, k₀), rfl⟩, ?_, ?_⟩
      · rw [hinv_split]; ac_rfl
      · rintro y (⟨hbad, _⟩ | ⟨k', hsome, _⟩)
        · cases hbad
        · have ht0 : t₀ = t := by cases hsome; rfl
          subst t₀
          have hne := RMutexStateRA.owner_ne_of_frag_zero (t := t) (t₀ := t) (k := k₀) (by
            apply valid_rmutex_auth_frag (γ := γ) (z :=
              r_rm * s_t * r_f * (Resource.singletonHeap ℓ 1 (.rmutex (some (t, k₀))) * s_pt *
                s_a * r_inv_rest))
            have heq : Resource.singletonRMutexState γ (RMutexStateRA.authElem (some (t, k₀))) *
                Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 0) *
                (r_rm * s_t * r_f * (Resource.singletonHeap ℓ 1 (.rmutex (some (t, k₀))) * s_pt *
                  s_a * r_inv_rest)) =
                r_rm * (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 0) * s_t) *
                  r_f * r_inv := by
              rw [hinv_split]; ac_rfl
            rwa [heq])
          exact False.elim (hne rfl)

/-- Helper: opening `rmutexInv ℓ γ P` while holding a positive thread token `fragElem t (k + 1)`
    rules out the unlocked branch and forces the physical and authoritative state to be
    `some (t, k)`. -/
private theorem open_rmutexInv_held_succ {ℓ : Loc} {γ : GName} {P : IProp} {t : ThreadId}
    {k m : ℕ} {w₀ : World (m + 1)} {act : Finset GName} {r_k r_rem r_inv s_t : Resource}
    (hvw : ValidWorld act w₀ r_inv)
    (hk : (IProp.knowInv γ (rmutexInv ℓ γ P)).holds (m + 1) w₀ r_k)
    (hv : URA.Valid (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (k + 1)) *
      s_t * r_rem * r_inv)) :
    ∃ (s_pt s_a r_inv_rest : Resource),
      r_inv = ((Resource.singletonHeap ℓ 1 (.rmutex (some (t, k))) * s_pt) *
        (Resource.singletonRMutexState γ (RMutexStateRA.authElem (some (t, k))) * s_a)) *
        r_inv_rest ∧
      (∀ r_γ' : Resource,
        (rmutexInv ℓ γ P).holds m (worldTruncOne w₀) r_γ' →
        ValidWorld act w₀ (r_γ' * r_inv_rest)) := by
  have hγw : w₀ γ = some (predOfIProp (rmutexInv ℓ γ P) m) :=
    (IProp.holds_knowInv_succ _ _ m w₀ r_k).mp hk
  rcases ValidWorld.openInv hvw hγw with ⟨r_γ, r_inv_rest, hinv_split, hinv_sat, hclose⟩
  rw [predHead_predOfIProp] at hinv_sat
  rcases (IProp.holds_or _ _ _ _ _).mp hinv_sat with hfree | hbusy
  · rcases (IProp.holds_sep _ _ _ _ _).mp hfree with ⟨r_pt, r_ap, rfl, _, hap⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hap with ⟨r_a, r_P₀, rfl, ha, _⟩
    rcases (IProp.holds_ownRes _ _ _ _).mp ha with ⟨s_a, rfl⟩
    have hbad := RMutexStateRA.count_eq_zero_of_auth_none (t := t) (n := k + 1) (by
      apply valid_rmutex_auth_frag (γ := γ) (z :=
        s_t * r_rem * (r_pt * s_a * r_P₀ * r_inv_rest))
      have heq : Resource.singletonRMutexState γ (RMutexStateRA.authElem none) *
          Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (k + 1)) *
          (s_t * r_rem * (r_pt * s_a * r_P₀ * r_inv_rest)) =
          Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (k + 1)) *
            s_t * r_rem * r_inv := by
        rw [hinv_split]; ac_rfl
      rwa [heq])
    omega
  · rcases (IProp.holds_ex _ _ _ _).mp hbusy with ⟨⟨t₀, k₀⟩, hpair⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hpair with ⟨r_pt, r_a, rfl, hpt, ha⟩
    rcases (IProp.holds_pointsTo _ _ _ _ _ _).mp hpt with ⟨s_pt, rfl⟩
    rcases (IProp.holds_ownRes _ _ _ _).mp ha with ⟨s_a, rfl⟩
    have heq_own : some (t₀, k₀) = some (t, k) := by
      apply RMutexStateRA.auth_eq_some_of_frag_succ (t := t) (n := k)
      apply valid_rmutex_auth_frag (γ := γ) (z :=
        s_t * r_rem * (Resource.singletonHeap ℓ 1 (.rmutex (some (t₀, k₀))) * s_pt *
          s_a * r_inv_rest))
      have heq : Resource.singletonRMutexState γ (RMutexStateRA.authElem (some (t₀, k₀))) *
          Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (k + 1)) *
          (s_t * r_rem * (Resource.singletonHeap ℓ 1 (.rmutex (some (t₀, k₀))) * s_pt *
            s_a * r_inv_rest)) =
          Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (k + 1)) *
            s_t * r_rem * r_inv := by
        rw [hinv_split]; ac_rfl
      rwa [heq]
    have ht0 : t₀ = t := by cases heq_own; rfl
    have hk0 : k₀ = k := by cases heq_own; rfl
    subst t₀; subst k₀
    exact ⟨s_pt, s_a, r_inv_rest, hinv_split,
      fun r_γ' hsat' ↦ hclose r_γ' (by rw [predHead_predOfIProp]; exact hsat')⟩

/-- Helper: committing a reentrant locked-to-locked recursive mutex transition
    `some (t, k₁) → some (t, k₂)` without touching the protected invariant `P`. -/
private theorem rmutex_reentrant_commit {ℓ : Loc} {γ : GName} {q : PosRat} {P : IProp}
    {t : ThreadId} {k₁ k₂ m : ℕ} {w₀ : World (m + 1)} {act : Finset GName}
    {r_rm r_f r_inv s_pt s_a s_t r_inv_rest : Resource}
    (hwf₀ : WorldWF w₀)
    (hrm : (isRMutex ℓ γ q P).holds (m + 1) w₀ r_rm)
    (hinv_split : r_inv =
      ((Resource.singletonHeap ℓ 1 (.rmutex (some (t, k₁))) * s_pt) *
        (Resource.singletonRMutexState γ (RMutexStateRA.authElem (some (t, k₁))) * s_a)) *
        r_inv_rest)
    (hclose : ∀ r_γ' : Resource, (rmutexInv ℓ γ P).holds m (worldTruncOne w₀) r_γ' →
      ValidWorld act w₀ (r_γ' * r_inv_rest))
    (hv : URA.Valid (r_rm * (Resource.singletonRMutexState γ
      (RMutexStateRA.fragElem t (k₁ + 1)) * s_t) * r_f * r_inv))
    (hfpu : FramePreservingUpdate
      (RMutexStateRA.authElem (some (t, k₁)) * RMutexStateRA.fragElem t (k₁ + 1))
      (RMutexStateRA.authElem (some (t, k₂)) * RMutexStateRA.fragElem t (k₂ + 1))) :
    ∃ (act' : Finset GName) (w' : World (m + 1)) (r' r_inv' : Resource),
      WorldExt w₀ w' ∧ WorldWF w' ∧ ValidWorld act' w' r_inv' ∧
      URA.Valid (r' * r_f * r_inv') ∧
      (r' * r_inv').heap =
        (Resource.singletonHeap ℓ 1 (.rmutex (some (t, k₂))) *
          (r_rm * (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (k₁ + 1)) * s_t) *
            (s_pt * (Resource.singletonRMutexState γ
              (RMutexStateRA.authElem (some (t, k₁))) * s_a) * r_inv_rest))).heap ∧
      (IProp.sep (isRMutex ℓ γ q P) (held γ t (k₂ + 1))).holds m (worldTruncOne w') r' := by
  let r_a' := Resource.singletonRMutexState γ (RMutexStateRA.authElem (some (t, k₂)))
  let r_t' := Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (k₂ + 1))
  have hv_pre : URA.Valid (Resource.singletonRMutexState γ
      (RMutexStateRA.authElem (some (t, k₁)) * RMutexStateRA.fragElem t (k₁ + 1)) *
      (Resource.singletonHeap ℓ 1 (.rmutex (some (t, k₁))) * s_pt * s_a * s_t *
        r_rm * r_f * r_inv_rest)) := by
    rw [Resource.singletonRMutexState_mul]
    have heq : Resource.singletonRMutexState γ (RMutexStateRA.authElem (some (t, k₁))) *
        Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (k₁ + 1)) *
        (Resource.singletonHeap ℓ 1 (.rmutex (some (t, k₁))) * s_pt * s_a * s_t *
          r_rm * r_f * r_inv_rest) =
        r_rm * (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (k₁ + 1)) * s_t) *
          r_f * r_inv := by
      rw [hinv_split]; ac_rfl
    rwa [heq]
  have hv_ghost := (Resource.fpu_rmutexState γ hfpu).apply hv_pre
  have hv_heap : URA.Valid (Resource.singletonHeap ℓ 1 (.rmutex (some (t, k₂))) *
      (Resource.singletonRMutexState γ
        (RMutexStateRA.authElem (some (t, k₂)) * RMutexStateRA.fragElem t (k₂ + 1)) *
        s_pt * s_a * s_t * r_rm * r_f * r_inv_rest)) := by
    refine (Resource.fpu_heap ℓ (.rmutex (some (t, k₁))) (.rmutex (some (t, k₂)))).apply ?_
    have heq : Resource.singletonHeap ℓ 1 (.rmutex (some (t, k₁))) *
        (Resource.singletonRMutexState γ
          (RMutexStateRA.authElem (some (t, k₂)) * RMutexStateRA.fragElem t (k₂ + 1)) *
          s_pt * s_a * s_t * r_rm * r_f * r_inv_rest) =
        Resource.singletonRMutexState γ
          (RMutexStateRA.authElem (some (t, k₂)) * RMutexStateRA.fragElem t (k₂ + 1)) *
          (Resource.singletonHeap ℓ 1 (.rmutex (some (t, k₁))) * s_pt * s_a * s_t *
            r_rm * r_f * r_inv_rest) := by ac_rfl
    rwa [heq]
  rw [Resource.singletonRMutexState_mul] at hv_heap
  let r_γ' := (Resource.singletonHeap ℓ 1 (.rmutex (some (t, k₂))) * s_pt) * (r_a' * s_a)
  have hγ'_sat : (rmutexInv ℓ γ P).holds m (worldTruncOne w₀) r_γ' := by
    refine (IProp.holds_or _ _ _ _ _).mpr
      (Or.inr ((IProp.holds_ex _ _ _ _).mpr ⟨(t, k₂), ?_⟩))
    exact (IProp.holds_sep _ _ _ _ _).mpr
      ⟨Resource.singletonHeap ℓ 1 (.rmutex (some (t, k₂))) * s_pt, r_a' * s_a, rfl,
        (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨s_pt, rfl⟩,
        (IProp.holds_ownRes _ _ _ _).mpr ⟨s_a, rfl⟩⟩
  refine ⟨act, w₀, r_rm * (r_t' * s_t), r_γ' * r_inv_rest,
    WorldExt.refl w₀, hwf₀, hclose r_γ' hγ'_sat, ?_, ?_, ?_⟩
  · have heq : r_rm * (r_t' * s_t) * r_f * (r_γ' * r_inv_rest) =
        Resource.singletonHeap ℓ 1 (.rmutex (some (t, k₂))) *
          (r_a' * r_t' * s_pt * s_a * s_t * r_rm * r_f * r_inv_rest) := by
      simp only [r_γ']; ac_rfl
    rwa [heq]
  · funext ℓ'
    simp only [Resource.heap_mul, r_γ', r_a', r_t', Resource.heap_singletonRMutexState,
      FracAgree.empty_mul]
    ac_rfl
  · exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_rm, r_t' * s_t, rfl,
      (isRMutex ℓ γ q P).step_mono w₀ r_rm hrm,
      (IProp.holds_ownRes _ _ _ _).mpr ⟨s_t, rfl⟩⟩

/-- Primitive reentrant acquire specification for `rmutexLock` when thread `t` already holds the
    lock (`n + 1 > 0`). Crucially, the protected invariant `P` is never touched or re-quantified,
    enabling both uniform Section 2 specs and Section 3 fixed-argument specs. -/
theorem rmutexLock_held_pos_spec (t : ThreadId) (ℓ : Loc) (γ : GName) (q : PosRat) (n : ℕ)
    (P : IProp) :
    HoareUnit t (IProp.sep (isRMutex ℓ γ q P) (held γ t (n + 1))) (rmutexLock ℓ)
      (IProp.sep (isRMutex ℓ γ q P) (held γ t (n + 2))) := by
  refine Hoare.conseq ?_ (rmutexLock_atomic_spec t ℓ
    (IProp.sep (isRMutex ℓ γ q P) (held γ t (n + 2)))) (fun _ ↦ Entails.refl _)
  refine Entails.mk fun k w r hwf _ hpre ↦ ?_
  induction k with
  | zero => exact AtomicUpdate.holds_zero w r
  | succ m ih =>
    refine AtomicUpdate.holds_succ_mk (ih (worldTruncOne w) hwf.truncOne
      ((IProp.sep (isRMutex ℓ γ q P) (held γ t (n + 1))).step_mono w r hpre)) ?_
    intro w₀ act r_f r_inv hext hwf₀ hvw hv
    have hpre₀ := (IProp.sep (isRMutex ℓ γ q P) (held γ t (n + 1))).world_mono r hext hpre
    rcases (IProp.holds_sep _ _ _ _ _).mp hpre₀ with ⟨r_rm, r_ho, rfl, hrm, hho⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hrm with ⟨r_k, r_h, _, hk, _⟩
    rcases (IProp.holds_ownRes _ _ _ _).mp hho with ⟨s_t, rfl⟩
    have hv_open : URA.Valid (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (n + 1)) *
        s_t * (r_rm * r_f) * r_inv) := by
      have heq : Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (n + 1)) *
          s_t * (r_rm * r_f) * r_inv =
          r_rm * (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (n + 1)) * s_t) *
            r_f * r_inv := by ac_rfl
      rwa [heq]
    rcases open_rmutexInv_held_succ hvw hk hv_open with ⟨s_pt, s_a, r_inv_rest, hinv_split, hclose⟩
    refine ⟨.rmutex (some (t, n)),
      r_rm * (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (n + 1)) * s_t) *
        (s_pt * (Resource.singletonRMutexState γ (RMutexStateRA.authElem (some (t, n))) * s_a) *
          r_inv_rest), ⟨some (t, n), rfl⟩, ?_, ?_⟩
    · rw [hinv_split]; ac_rfl
    · rintro y (⟨hbad, _⟩ | ⟨k', hsome, rfl⟩)
      · cases hbad
      · have hk' : k' = n := by cases hsome; rfl
        subst k'
        exact rmutex_reentrant_commit hwf₀ hrm hinv_split hclose hv
          (RMutexStateRA.fpu_acquire_pos t n)

/-- Uniform recursive mutex acquire specification (Section 2, lines 815–819), derived directly from
    `rmutexLock_atomic_spec` and `rmutexInv`:
    `{ℓ ↦_q rmutex γ P ∗ holds γ t n P} lock(ℓ) {ℓ ↦_q rmutex γ P ∗ holds γ t (n + 1) P}_t`. -/
theorem rmutexLock_spec (t : ThreadId) (ℓ : Loc) (γ : GName) (q : PosRat) (n : ℕ) (P : IProp) :
    HoareUnit t (IProp.sep (isRMutex ℓ γ q P) (holds γ t n P)) (rmutexLock ℓ)
      (IProp.sep (isRMutex ℓ γ q P) (holds γ t (n + 1) P)) := by
  cases n with
  | zero => exact rmutexLock_held_zero_spec t ℓ γ q P
  | succ n' =>
    have hfr := Hoare.frame (rmutexLock_held_pos_spec t ℓ γ q n' P) P
    refine Hoare.conseq ?_ hfr fun v ↦ ?_
    · refine (IProp.sep_mono (Entails.refl _) (IProp.sep_comm P _).mp).trans ?_
      exact (IProp.sep_assoc _ _ _).mpr
    · exact (IProp.sep_assoc _ _ _).mp.trans
        (IProp.sep_mono (Entails.refl _) (IProp.sep_comm _ _).mp)

/-- Primitive final-release specification for `rmutexUnlock` when thread `t` holds count `1`,
    returning `P` into the lock invariant. -/
theorem rmutexUnlock_held_one_spec (t : ThreadId) (ℓ : Loc) (γ : GName) (q : PosRat) (P : IProp) :
    HoareUnit t (IProp.sep (isRMutex ℓ γ q P) (IProp.sep P (held γ t 1))) (rmutexUnlock ℓ)
      (IProp.sep (isRMutex ℓ γ q P) (held γ t 0)) := by
  refine Hoare.conseq ?_ (rmutexUnlock_atomic_spec t ℓ
    (IProp.sep (isRMutex ℓ γ q P) (held γ t 0))) (fun _ ↦ Entails.refl _)
  refine Entails.mk fun k w r hwf _ hpre ↦ ?_
  induction k with
  | zero => exact AtomicUpdate.holds_zero w r
  | succ m ih =>
    refine AtomicUpdate.holds_succ_mk (ih (worldTruncOne w) hwf.truncOne
      ((IProp.sep (isRMutex ℓ γ q P) (IProp.sep P (held γ t 1))).step_mono w r hpre)) ?_
    intro w₀ act r_f r_inv hext hwf₀ hvw hv
    have hpre₀ := (IProp.sep (isRMutex ℓ γ q P) (IProp.sep P (held γ t 1))).world_mono r hext hpre
    rcases (IProp.holds_sep _ _ _ _ _).mp hpre₀ with ⟨r_rm, r_ho, rfl, hrm, hho⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hrm with ⟨r_k, r_h, _, hk, _⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hho with ⟨r_P, r_t, rfl, hP, ht⟩
    rcases (IProp.holds_ownRes _ _ _ _).mp ht with ⟨s_t, rfl⟩
    have hv_open : URA.Valid (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 1) *
        s_t * (r_rm * r_P * r_f) * r_inv) := by
      have heq : Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 1) *
          s_t * (r_rm * r_P * r_f) * r_inv =
          r_rm * (r_P * (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 1) * s_t)) *
            r_f * r_inv := by ac_rfl
      rwa [heq]
    rcases open_rmutexInv_held_succ hvw hk hv_open with ⟨s_pt, s_a, r_inv_rest, hinv_split, hclose⟩
    refine ⟨.rmutex (some (t, 0)),
      r_rm * (r_P * (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 1) * s_t)) *
        (s_pt * (Resource.singletonRMutexState γ (RMutexStateRA.authElem (some (t, 0))) * s_a) *
          r_inv_rest), ⟨0, rfl⟩, ?_, ?_⟩
    · rw [hinv_split]; ac_rfl
    · rintro y (⟨_, rfl⟩ | ⟨k', hbad, _⟩)
      · let r_a' := Resource.singletonRMutexState γ (RMutexStateRA.authElem none)
        let r_t' := Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 0)
        have hfpu := Resource.fpu_rmutexState γ (RMutexStateRA.fpu_release_one t)
        have hv_pre : URA.Valid (Resource.singletonRMutexState γ
            (RMutexStateRA.authElem (some (t, 0)) * RMutexStateRA.fragElem t 1) *
            (Resource.singletonHeap ℓ 1 (.rmutex (some (t, 0))) * s_pt * s_a * s_t * r_P *
              r_rm * r_f * r_inv_rest)) := by
          rw [Resource.singletonRMutexState_mul]
          have heq : Resource.singletonRMutexState γ (RMutexStateRA.authElem (some (t, 0))) *
              Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 1) *
              (Resource.singletonHeap ℓ 1 (.rmutex (some (t, 0))) * s_pt * s_a * s_t * r_P *
                r_rm * r_f * r_inv_rest) =
              r_rm * (r_P * (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t 1) *
                s_t)) * r_f * r_inv := by
            rw [hinv_split]; ac_rfl
          rwa [heq]
        have hv_ghost := hfpu.apply hv_pre
        have hv_heap : URA.Valid (Resource.singletonHeap ℓ 1 (.rmutex none) *
            (Resource.singletonRMutexState γ
              (RMutexStateRA.authElem none * RMutexStateRA.fragElem t 0) *
              s_pt * s_a * s_t * r_P * r_rm * r_f * r_inv_rest)) := by
          refine (Resource.fpu_heap ℓ (.rmutex (some (t, 0))) (.rmutex none)).apply ?_
          have heq : Resource.singletonHeap ℓ 1 (.rmutex (some (t, 0))) *
              (Resource.singletonRMutexState γ
                (RMutexStateRA.authElem none * RMutexStateRA.fragElem t 0) *
                s_pt * s_a * s_t * r_P * r_rm * r_f * r_inv_rest) =
              Resource.singletonRMutexState γ
                (RMutexStateRA.authElem none * RMutexStateRA.fragElem t 0) *
                (Resource.singletonHeap ℓ 1 (.rmutex (some (t, 0))) * s_pt * s_a * s_t * r_P *
                  r_rm * r_f * r_inv_rest) := by ac_rfl
          rwa [heq]
        rw [Resource.singletonRMutexState_mul] at hv_heap
        let r_γ' := (Resource.singletonHeap ℓ 1 (.rmutex none) * s_pt) * ((r_a' * s_a) * r_P)
        have hγ'_sat : (rmutexInv ℓ γ P).holds m (worldTruncOne w₀) r_γ' := by
          refine (IProp.holds_or _ _ _ _ _).mpr (Or.inl ?_)
          refine (IProp.holds_sep _ _ _ _ _).mpr
            ⟨Resource.singletonHeap ℓ 1 (.rmutex none) * s_pt, (r_a' * s_a) * r_P, rfl,
              (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨s_pt, rfl⟩, ?_⟩
          exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_a' * s_a, r_P, rfl,
            (IProp.holds_ownRes _ _ _ _).mpr ⟨s_a, rfl⟩, P.step_mono w₀ r_P hP⟩
        have hvw' := hclose r_γ' hγ'_sat
        refine ⟨act, w₀, r_rm * (r_t' * s_t), r_γ' * r_inv_rest,
          WorldExt.refl w₀, hwf₀, hvw', ?_, ?_, ?_⟩
        · have heq : r_rm * (r_t' * s_t) * r_f * (r_γ' * r_inv_rest) =
              Resource.singletonHeap ℓ 1 (.rmutex none) *
                (r_a' * r_t' * s_pt * s_a * s_t * r_P * r_rm * r_f * r_inv_rest) := by
            simp only [r_γ']; ac_rfl
          rwa [heq]
        · funext ℓ'
          simp only [Resource.heap_mul, r_γ', r_a', r_t', Resource.heap_singletonRMutexState,
            FracAgree.empty_mul]
          ac_rfl
        · exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_rm, r_t' * s_t, rfl,
            (isRMutex ℓ γ q P).step_mono w₀ r_rm hrm,
            (IProp.holds_ownRes _ _ _ _).mpr ⟨s_t, rfl⟩⟩
      · cases hbad

/-- Primitive reentrant release specification for `rmutexUnlock` when thread `t` holds count
    `n + 2 ≥ 2`. The protected resource `P` is never touched or re-quantified. -/
theorem rmutexUnlock_held_succ_spec (t : ThreadId) (ℓ : Loc) (γ : GName) (q : PosRat) (n : ℕ)
    (P : IProp) :
    HoareUnit t (IProp.sep (isRMutex ℓ γ q P) (held γ t (n + 2))) (rmutexUnlock ℓ)
      (IProp.sep (isRMutex ℓ γ q P) (held γ t (n + 1))) := by
  refine Hoare.conseq ?_ (rmutexUnlock_atomic_spec t ℓ
    (IProp.sep (isRMutex ℓ γ q P) (held γ t (n + 1)))) (fun _ ↦ Entails.refl _)
  refine Entails.mk fun k w r hwf _ hpre ↦ ?_
  induction k with
  | zero => exact AtomicUpdate.holds_zero w r
  | succ m ih =>
    refine AtomicUpdate.holds_succ_mk (ih (worldTruncOne w) hwf.truncOne
      ((IProp.sep (isRMutex ℓ γ q P) (held γ t (n + 2))).step_mono w r hpre)) ?_
    intro w₀ act r_f r_inv hext hwf₀ hvw hv
    have hpre₀ := (IProp.sep (isRMutex ℓ γ q P) (held γ t (n + 2))).world_mono r hext hpre
    rcases (IProp.holds_sep _ _ _ _ _).mp hpre₀ with ⟨r_rm, r_ho, rfl, hrm, hho⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hrm with ⟨r_k, r_h, _, hk, _⟩
    rcases (IProp.holds_ownRes _ _ _ _).mp hho with ⟨s_t, rfl⟩
    have hv_open : URA.Valid (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (n + 2)) *
        s_t * (r_rm * r_f) * r_inv) := by
      have heq : Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (n + 2)) *
          s_t * (r_rm * r_f) * r_inv =
          r_rm * (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (n + 2)) * s_t) *
            r_f * r_inv := by ac_rfl
      rwa [heq]
    rcases open_rmutexInv_held_succ hvw hk hv_open with ⟨s_pt, s_a, r_inv_rest, hinv_split, hclose⟩
    refine ⟨.rmutex (some (t, n + 1)),
      r_rm * (Resource.singletonRMutexState γ (RMutexStateRA.fragElem t (n + 2)) * s_t) *
        (s_pt * (Resource.singletonRMutexState γ (RMutexStateRA.authElem (some (t, n + 1))) *
          s_a) * r_inv_rest), ⟨n + 1, rfl⟩, ?_, ?_⟩
    · rw [hinv_split]; ac_rfl
    · rintro y (⟨hbad, _⟩ | ⟨k', hsome, rfl⟩)
      · cases hbad
      · have hk' : k' = n := by cases hsome; rfl
        subst k'
        exact rmutex_reentrant_commit hwf₀ hrm hinv_split hclose hv
          (RMutexStateRA.fpu_release_succ t n)

/-- Uniform recursive mutex release specification (Section 2, lines 820–823), derived directly from
    `rmutexUnlock_atomic_spec` and `rmutexInv`:
    `{ℓ ↦_q rmutex γ P ∗ holds γ t (n + 1) P} unlock(ℓ) {ℓ ↦_q rmutex γ P ∗ holds γ t n P}_t`. -/
theorem rmutexUnlock_spec (t : ThreadId) (ℓ : Loc) (γ : GName) (q : PosRat) (n : ℕ) (P : IProp) :
    HoareUnit t (IProp.sep (isRMutex ℓ γ q P) (holds γ t (n + 1) P)) (rmutexUnlock ℓ)
      (IProp.sep (isRMutex ℓ γ q P) (holds γ t n P)) := by
  cases n with
  | zero => exact rmutexUnlock_held_one_spec t ℓ γ q P
  | succ n' =>
    have hfr := Hoare.frame (rmutexUnlock_held_succ_spec t ℓ γ q n' P) P
    refine Hoare.conseq ?_ hfr fun v ↦ ?_
    · refine (IProp.sep_mono (Entails.refl _) (IProp.sep_comm P _).mp).trans ?_
      exact (IProp.sep_assoc _ _ _).mpr
    · exact (IProp.sep_assoc _ _ _).mp.trans
        (IProp.sep_mono (Entails.refl _) (IProp.sep_comm _ _).mp)

end Papers.arxiv_2601_22557
