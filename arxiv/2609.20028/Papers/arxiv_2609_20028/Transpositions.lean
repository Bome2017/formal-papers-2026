module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel P. Byott, Edgar Jasko, "Magma
   Automorphisms and Quasi-Linear Cycle Sets", arXiv:2609.20028,
   https://arxiv.org/abs/2609.20028. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20028.BasicProps
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Transpositions and Their Magma Automorphism Groups

Formalization of Section 3 of Nigel P. Byott and Edgar Jasko, *Magma Automorphisms and
Quasi-Linear Cycle Sets* (`arXiv:2609.20028`), using standard Lean axioms only.

## Main declarations

- `suppSet`: the support $\mathrm{Supp}(\tau) = \{a \in A : \tau(a) \neq a\}$ of a permutation.
- `image_suppSet_tauTilde_eq`, `mem_image_add_supp_iff_of_not_mem`, `image_add_supp_sdiff_eq`:
  Proposition 3.1 on translates of $S = \mathrm{Supp}(\tilde{\tau})$ under
  $\mathrm{Aut}_{\mathrm{mag}}(A, \tau)$.
- `swapSymo`: a transposition $(a\;b) \in \mathrm{Sym}_0(A)$ for nonzero $a, b \in A$.
- `autMag_swap_eq`, `autMag_swap_eq_of_isUnit`, `mem_autMag_swap_iff`,
  `autMag_swap_eq_bot_of_ne_neg`, `autMag_swap_eq_of_eq_neg`, `conjectureHoldsForPair_swap`:
  Theorem 3.2 determining $\mathrm{Aut}_{\mathrm{mag}}(C_n, (a\;b))$ when $n > 2$ and
  $\gcd(b - a, n) = 1$, and showing Conjecture 1.2 holds for $(C_n, (a\;b))$.
-/

public section

namespace Papers.arxiv_2609_20028

section Support

/-- The support $\mathrm{Supp}(\tau) = \{a \in A : \tau(a) \neq a\}$ of a permutation $\tau$
(Section 3). -/
def suppSet {A : Type*} (τ : Equiv.Perm A) : Set A :=
  {a : A | τ a ≠ a}

theorem suppSet_def {A : Type*} (τ : Equiv.Perm A) : suppSet τ = {a : A | τ a ≠ a} := by rfl

@[simp]
theorem mem_suppSet_iff {A : Type*} {τ : Equiv.Perm A} {a : A} :
    a ∈ suppSet τ ↔ τ a ≠ a := Iff.rfl

variable {A : Type*} [AddCommGroup A]

/-- If $\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$, then
$\sigma(a) \in \mathrm{Supp}(\tilde{\tau})$ iff $a \in \mathrm{Supp}(\tilde{\tau})$
(first step of Proposition 3.1). -/
theorem apply_mem_suppSet_tauTilde_iff {τ σ : symo A} (hσ : σ ∈ autMag τ) (a : A) :
    σ.1 a ∈ suppSet (tauTilde τ).1 ↔ a ∈ suppSet (tauTilde τ).1 := by
  have hcomm := DFunLike.congr_fun (commute_tauTilde_perm_of_mem_autMag hσ) a
  simp only [Equiv.Perm.mul_apply] at hcomm
  rw [mem_suppSet_iff, mem_suppSet_iff, ← hcomm]
  exact σ.1.injective.ne_iff

/-- If $\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$, then
$\sigma(\mathrm{Supp}(\tilde{\tau})) = \mathrm{Supp}(\tilde{\tau})$ (Proposition 3.1). -/
theorem image_suppSet_tauTilde_eq {τ σ : symo A} (hσ : σ ∈ autMag τ) :
    σ.1 '' suppSet (tauTilde τ).1 = suppSet (tauTilde τ).1 := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (apply_mem_suppSet_tauTilde_iff hσ a).mpr ha
  · intro hx
    refine ⟨σ.1.symm x, ?_, Equiv.apply_symm_apply σ.1 x⟩
    rw [← apply_mem_suppSet_tauTilde_iff hσ, Equiv.apply_symm_apply]
    exact hx

/-- For $a \notin \mathrm{Supp}(\tilde{\tau})$ and $b \in A$, we have
$a \in b + \mathrm{Supp}(\tilde{\tau})$ if and only if $a \cdot_\tau b \neq b$
(key equivalence in Proposition 3.1). -/
theorem mem_image_add_supp_iff_tauMul_ne {τ : symo A} {a : A}
    (ha : a ∉ suppSet (tauTilde τ).1) (b : A) :
    a ∈ (fun s ↦ b + s) '' suppSet (tauTilde τ).1 ↔ tauMul τ a b ≠ b := by
  rw [mem_suppSet_iff, not_not, tauTilde_apply] at ha
  have hneg : τ.1 (-a) = -a := by
    have h := congrArg Neg.neg ha
    simpa only [neg_neg] using h
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [mem_suppSet_iff, tauTilde_apply] at hs
    rw [tauMul_apply, hneg, sub_neg_eq_add]
    intro heq
    have h1 : τ.1 (-s) = -s := by
      have hsub : b - (b + s) = -s := by abel
      rw [hsub] at heq
      have h2 := congrArg (fun x ↦ x - (b + s)) heq
      simpa only [add_sub_cancel_right, sub_add_cancel_left] using h2
    exact hs (by rw [h1, neg_neg])
  · intro hne
    refine ⟨a - b, ?_, add_sub_cancel b a⟩
    rw [mem_suppSet_iff, tauTilde_apply]
    intro heq
    apply hne
    have h1 : τ.1 (b - a) = b - a := by
      have hneg' : -(a - b) = b - a := by abel
      rw [hneg'] at heq
      have h2 := congrArg Neg.neg heq
      simpa only [neg_neg, neg_sub] using h2
    rw [tauMul_apply, h1, hneg]
    abel

/-- Elementwise form of Proposition 3.1: for $\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$,
$b \in A$, and $x \notin \mathrm{Supp}(\tilde{\tau})$, we have
$x \in \sigma(b + \mathrm{Supp}(\tilde{\tau})) \iff x \in \sigma(b) + \mathrm{Supp}(\tilde{\tau})$.
-/
theorem mem_image_add_supp_iff_of_not_mem {τ σ : symo A} (hσ : σ ∈ autMag τ) (b : A) {x : A}
    (hx : x ∉ suppSet (tauTilde τ).1) :
    x ∈ σ.1 '' ((fun s ↦ b + s) '' suppSet (tauTilde τ).1) ↔
      x ∈ (fun s ↦ σ.1 b + s) '' suppSet (tauTilde τ).1 := by
  set a : A := σ.1.symm x
  have hax : σ.1 a = x := Equiv.apply_symm_apply σ.1 x
  have ha : a ∉ suppSet (tauTilde τ).1 := fun hmem ↦
    hx (hax ▸ (apply_mem_suppSet_tauTilde_iff hσ a).mpr hmem)
  rw [← hax, σ.1.injective.mem_set_image, mem_image_add_supp_iff_tauMul_ne ha b,
    mem_image_add_supp_iff_tauMul_ne (hax.symm ▸ hx) (σ.1 b),
    ← σ.1.injective.ne_iff, (mem_autMag_iff.mp hσ) a b]

/-- Proposition 3.1: for any abelian group $A$, $\tau \in \mathrm{Sym}_0(A)$,
$\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$, and $b \in A$, letting
$S = \mathrm{Supp}(\tilde{\tau})$, we have
$\sigma(b + S) \setminus S = (\sigma(b) + S) \setminus S$. -/
theorem image_add_supp_sdiff_eq {τ σ : symo A} (hσ : σ ∈ autMag τ) (b : A) :
    σ.1 '' ((fun s ↦ b + s) '' suppSet (tauTilde τ).1) \ suppSet (tauTilde τ).1 =
      ((fun s ↦ σ.1 b + s) '' suppSet (tauTilde τ).1) \ suppSet (tauTilde τ).1 := by
  ext x
  simp only [Set.mem_sdiff]
  constructor
  · rintro ⟨hx, hxS⟩; exact ⟨(mem_image_add_supp_iff_of_not_mem hσ b hxS).mp hx, hxS⟩
  · rintro ⟨hx, hxS⟩; exact ⟨(mem_image_add_supp_iff_of_not_mem hσ b hxS).mpr hx, hxS⟩

/-- Image-difference form of Proposition 3.1:
$\sigma((b + S) \setminus S) = (\sigma(b) + S) \setminus S$. -/
theorem image_add_supp_sdiff_eq' {τ σ : symo A} (hσ : σ ∈ autMag τ) (b : A) :
    σ.1 '' (((fun s ↦ b + s) '' suppSet (tauTilde τ).1) \ suppSet (tauTilde τ).1) =
      ((fun s ↦ σ.1 b + s) '' suppSet (tauTilde τ).1) \ suppSet (tauTilde τ).1 := by
  rw [Set.image_sdiff σ.1.injective, image_suppSet_tauTilde_eq hσ, image_add_supp_sdiff_eq hσ b]

end Support

section SwapSymo

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

/-- The transposition $(a\;b) \in \mathrm{Sym}_0(A)$ associated to nonzero elements
$a, b \in A$. -/
def swapSymo {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) : symo A :=
  ⟨Equiv.swap a b, mem_symo_iff.mpr (Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm)⟩

@[simp]
theorem swapSymo_apply {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (x : A) :
    (swapSymo ha hb).1 x = Equiv.swap a b x := by rfl

theorem swapSymo_comm {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    swapSymo ha hb = swapSymo hb ha := by
  ext x
  simp only [swapSymo_apply, Equiv.swap_comm]

theorem tauTilde_swapSymo {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    tauTilde (swapSymo ha hb) = swapSymo (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb) := by
  ext x
  simp only [tauTilde_apply, swapSymo_apply]
  by_cases hxa : x = -a
  · subst hxa; simp
  · by_cases hxb : x = -b
    · subst hxb; simp
    · have h1 : -x ≠ a := fun h ↦ hxa (by rw [← h, neg_neg])
      have h2 : -x ≠ b := fun h ↦ hxb (by rw [← h, neg_neg])
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, neg_neg, Equiv.swap_apply_of_ne_of_ne hxa hxb]

theorem suppSet_swapSymo {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    suppSet (swapSymo ha hb).1 = {a, b} := by
  ext x
  simp only [mem_suppSet_iff, swapSymo_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hne
    by_contra h
    push Not at h
    exact hne (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
  · rintro (rfl | rfl)
    · rw [Equiv.swap_apply_left]; exact hab.symm
    · rw [Equiv.swap_apply_right]; exact hab

theorem suppSet_tauTilde_swapSymo {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    suppSet (tauTilde (swapSymo ha hb)).1 = {-a, -b} := by
  rw [tauTilde_swapSymo]
  exact suppSet_swapSymo (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb) (neg_inj.ne.mpr hab)

/-- When $b = -a$, the negation involution belongs to $\mathrm{Aut}_{\mathrm{mag}}(A, (a\;b))$. -/
theorem negSymo_mem_autMag_swap {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (heq : b = -a) :
    negSymo A ∈ autMag (swapSymo ha hb) := by
  rw [mem_autMag_comm, autMag_of_mem_addAut negSymo_mem_addAutSubgroup]
  change swapSymo ha hb * negSymo A = negSymo A * swapSymo ha hb
  ext x
  simp only [symo_mul_apply, swapSymo_apply, negSymo_apply]
  have htilde := DFunLike.congr_fun (congrArg Subtype.val (tauTilde_swapSymo ha hb)) x
  simp only [tauTilde_apply, swapSymo_apply] at htilde
  have hcomm : Equiv.swap (-a) (-b) x = Equiv.swap a b x := by
    rw [heq, neg_neg, Equiv.swap_comm]
  rw [hcomm] at htilde
  simpa only [neg_neg] using congrArg Neg.neg htilde

end SwapSymo

section TranspositionsZMod

/-- In $\mathrm{ZMod}\,n$ with $n > 0$, an element $x$ is a unit if and only if
$\gcd(x.\mathrm{val}, n) = 1$. -/
theorem isUnit_iff_coprime_val {n : ℕ} (hn : 0 < n) (x : ZMod n) :
    IsUnit x ↔ Nat.Coprime x.val n := by
  have : NeZero n := ⟨by omega⟩
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

private theorem zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have hlt : x.val < 3 := x.val_lt
  have hval : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
  rcases hval with h | h | h
  · left; rw [← ZMod.natCast_zmod_val x, h]; rfl
  · right; left; rw [← ZMod.natCast_zmod_val x, h]; rfl
  · right; right; rw [← ZMod.natCast_zmod_val x, h]; rfl

private theorem autMag_swap_zmod3 {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (σ : symo (ZMod 3)) :
    σ ∈ autMag (swapSymo ha hb) ↔ if b = -a then σ = 1 ∨ σ = negSymo (ZMod 3) else σ = 1 := by
  have hba : b = -a := by
    rcases zmod3_cases a with rfl | rfl | rfl
    · exact absurd rfl ha
    · rcases zmod3_cases b with rfl | rfl | rfl
      · exact absurd rfl hb
      · exact absurd rfl hab
      · decide
    · rcases zmod3_cases b with rfl | rfl | rfl
      · exact absurd rfl hb
      · decide
      · exact absurd rfl hab
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hba h]
  constructor
  · intro _
    have h1ne0 : σ.1 1 ≠ 0 := fun h ↦
      absurd (σ.1.injective (h.trans (symo_apply_zero σ).symm)) (by decide)
    rcases zmod3_cases (σ.1 1) with h1 | h1 | h1
    · exact absurd h1 h1ne0
    · left; ext x
      rcases zmod3_cases x with rfl | rfl | rfl
      · exact symo_apply_zero σ
      · exact h1
      · rcases zmod3_cases (σ.1 2) with h2 | h2 | h2
        · exact absurd (σ.1.injective (h2.trans (symo_apply_zero σ).symm)) (by decide)
        · exact absurd (σ.1.injective (h2.trans h1.symm)) (by decide)
        · exact h2
    · right; ext x
      simp only [negSymo_apply]
      rcases zmod3_cases x with rfl | rfl | rfl
      · exact (symo_apply_zero σ).trans (by decide)
      · exact h1.trans (by decide)
      · rcases zmod3_cases (σ.1 2) with h2 | h2 | h2
        · exact absurd (σ.1.injective (h2.trans (symo_apply_zero σ).symm)) (by decide)
        · exact h2.trans (by decide)
        · exact absurd (σ.1.injective (h2.trans h1.symm)) (by decide)
  · rintro (rfl | rfl)
    · exact (autMag _).one_mem
    · exact negSymo_mem_autMag_swap ha hb hba

private theorem tauTilde_not_mem_autMag_swap {n : ℕ} (hn : 3 < n) {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hu : IsUnit (b - a)) (hb2a : b ≠ 2 * a) :
    tauTilde (swapSymo ha hb) ∉ autMag (swapSymo ha hb) := by
  have : NeZero n := ⟨by omega⟩
  intro hmem
  set x : ZMod n := -(2 * a)
  set y : ZMod n := b - 2 * a
  have h2ne0 : (2 : ZMod n) ≠ 0 := fun h2 ↦ by
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h2)
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have hx1 : -x ≠ a := fun h ↦ by
    have h1 : 2 * a = a := by simpa only [x, neg_neg] using h
    have h2 := congrArg (fun z ↦ z - a) h1
    exact ha (by simpa only [two_mul, add_sub_cancel_right, sub_self] using h2)
  have hx2 : -x ≠ b := fun h ↦ by
    have h1 : 2 * a = b := by simpa only [x, neg_neg] using h
    exact hb2a h1.symm
  have hτnx : (swapSymo ha hb).1 (-x) = -x := Equiv.swap_apply_of_ne_of_ne hx1 hx2
  have htx : (tauTilde (swapSymo ha hb)).1 x = x := by
    simp only [tauTilde_apply, hτnx, neg_neg]
  have hy1 : -y ≠ a := fun h ↦ by
    have h1 : 2 * a - b = a := by rwa [show -(b - 2 * a) = 2 * a - b by abel] at h
    have h2 := congrArg (fun z ↦ z + b - a) h1
    have hl : 2 * a - b + b - a = a := by ring
    have hr : a + b - a = b := by ring
    rw [hl, hr] at h2
    exact hab h2
  have hy2 : -y ≠ b := fun h ↦ by
    have h1 : 2 * a - b = b := by rwa [show -(b - 2 * a) = 2 * a - b by abel] at h
    have h2 := congrArg (fun z ↦ b - z) h1
    have hl : b - (2 * a - b) = (2 : ZMod n) * (b - a) := by ring
    rw [hl, sub_self] at h2
    exact h2ne0 (hu.mul_left_eq_zero.mp h2)
  have hty : (tauTilde (swapSymo ha hb)).1 y = y := by
    simp only [tauTilde_apply, swapSymo_apply, Equiv.swap_apply_of_ne_of_ne hy1 hy2, neg_neg]
  have hmul : tauMul (swapSymo ha hb) x y = -a := by
    rw [tauMul_apply, show y - x = b by dsimp only [x, y]; ring, hτnx, swapSymo_apply,
      Equiv.swap_apply_right]
    dsimp only [x]; ring
  have heq := (mem_autMag_iff.mp hmem) x y
  rw [htx, hty, hmul] at heq
  have hta : (tauTilde (swapSymo ha hb)).1 (-a) = -b := by
    simp only [tauTilde_apply, swapSymo_apply, neg_neg, Equiv.swap_apply_left]
  rw [hta] at heq
  exact hab (neg_inj.mp heq).symm

/-- Core case of Theorem 3.2: $n > 3$, $b - a$ is a unit, and $b \neq 2a$. -/
private theorem mem_autMag_swap_aux {n : ℕ} (hn : 3 < n) {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hu : IsUnit (b - a)) (hb2a : b ≠ 2 * a)
    (σ : symo (ZMod n)) (hσ : σ ∈ autMag (swapSymo ha hb)) :
    if b = -a then σ = 1 ∨ σ = negSymo (ZMod n) else σ = 1 := by
  have : NeZero n := ⟨by omega⟩
  set τ := swapSymo ha hb
  set S : Set (ZMod n) := suppSet (tauTilde τ).1
  have hS : S = {-a, -b} := suppSet_tauTilde_swapSymo ha hb hab
  set u : ZMod n := a - b
  have hu' : IsUnit u := by rw [show u = -(b - a) by dsimp only [u]; abel]; exact hu.neg
  obtain ⟨uUnit, huUnit⟩ := hu'
  set uInv : ZMod n := ((uUnit⁻¹ : (ZMod n)ˣ) : ZMod n)
  have hu_mul : u * uInv = 1 := by
    dsimp only [uInv]; rw [← huUnit, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have huInv_mul : uInv * u = 1 := by rw [mul_comm, hu_mul]
  let f : ℕ → ZMod n := fun k ↦ (k : ZMod n) * u
  let idx : ZMod n → ℕ := fun x ↦ (x * uInv).val
  have hidx_lt : ∀ x : ZMod n, idx x < n := fun x ↦ ZMod.val_lt (x * uInv)
  have hf_idx : ∀ x : ZMod n, f (idx x) = x := fun x ↦ by
    dsimp only [f, idx]; rw [ZMod.natCast_zmod_val, mul_assoc, huInv_mul, mul_one]
  have hf_inj : ∀ {j k : ℕ}, j < n → k < n → f j = f k → j = k := fun {j k} hj hk hjk ↦ by
    have hcast : (j : ZMod n) = (k : ZMod n) := by
      have h' := congrArg (fun z ↦ z * uInv) hjk
      simpa only [f, mul_assoc, hu_mul, mul_one] using h'
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hk] at hval
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_n : f n = 0 := by simp [f]
  have hf_succ : ∀ k : ℕ, f (k + 1) = f k + u := fun k ↦ by dsimp only [f]; push_cast; ring
  have hf_sub : ∀ {k : ℕ}, k ≤ n → f (n - k) = -f k := fun hk ↦ by
    dsimp only [f]; rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub, neg_mul]
  have hne0_of_lt : ∀ {m : ℕ}, 0 < m → m < n → (m : ZMod n) ≠ 0 := fun {m} hm0 hmn hm ↦ by
    have := Nat.le_of_dvd hm0 ((ZMod.natCast_eq_zero_iff m n).mp hm); omega
  have hu_ne : u ≠ 0 := fun h ↦ by
    have h1 : (1 : ZMod n) = 0 := by rw [← hu_mul, h, zero_mul]
    exact hne0_of_lt (m := 1) (by omega) (by omega) (by simpa using h1)
  have hf_ne_succ : ∀ k : ℕ, f k ≠ f (k + 1) := fun k h ↦
    hu_ne (add_eq_left.mp ((hf_succ k).symm.trans h.symm))
  set j₀ : ℕ := idx (-a)
  have hj₀_lt : j₀ < n := hidx_lt (-a)
  have hf_j₀ : f j₀ = -a := hf_idx (-a)
  have hf_j₀_succ : f (j₀ + 1) = -b := by rw [hf_succ, hf_j₀]; dsimp only [u]; abel
  have hj₀_ge : 1 ≤ j₀ := by
    by_contra h
    rw [show j₀ = 0 by omega, hf_zero] at hf_j₀
    exact ha (neg_eq_zero.mp hf_j₀.symm)
  have hj₀_le : j₀ ≤ n - 2 := by
    by_contra h
    rw [show j₀ + 1 = n by omega, hf_n] at hf_j₀_succ
    exact hb (neg_eq_zero.mp hf_j₀_succ.symm)
  have hmemS_iff : ∀ {m : ℕ}, m < n → (f m ∈ S ↔ m = j₀ ∨ m = j₀ + 1) := fun hm ↦ by
    rw [hS, ← hf_j₀, ← hf_j₀_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (hf_inj hm hj₀_lt h))
      (fun h ↦ Or.inr (hf_inj hm (by omega) h)),
      fun h ↦ h.elim (fun h ↦ Or.inl (h ▸ rfl)) (fun h ↦ Or.inr (h ▸ rfl))⟩
  have h0_not_S : (0 : ZMod n) ∉ S := by rw [← hf_zero, hmemS_iff (by omega)]; omega
  let T : ℕ → Set (ZMod n) := fun j ↦ {f j, f (j + 1)}
  let T' : ℕ → Set (ZMod n) := fun j ↦ T j \ S
  have hT_eq_trans : ∀ j : ℕ, T j = (fun s ↦ (a + f j) + s) '' S := fun j ↦ by
    rw [hS, Set.image_pair, show a + f j + -a = f j by abel,
      show a + f j + -b = f (j + 1) by rw [hf_succ]; dsimp only [u]; abel]
  have himage_T' : ∀ j : ℕ, ∃ j' < n, σ.1 '' T' j = T' j' := fun j ↦ by
    refine ⟨idx (σ.1 (a + f j) - a), hidx_lt _, ?_⟩
    dsimp only [T']
    rw [hT_eq_trans j, image_add_supp_sdiff_eq' hσ (a + f j), hT_eq_trans,
      show a + f (idx (σ.1 (a + f j) - a)) = σ.1 (a + f j) by rw [hf_idx]; abel]
  have hf_succ_memS : ∀ {j : ℕ}, j < n → (f (j + 1) ∈ S ↔ j = j₀ - 1 ∨ j = j₀) := fun {j} hj ↦ by
    by_cases hjn : j = n - 1
    · subst hjn; rw [show n - 1 + 1 = n by omega, hf_n]
      exact ⟨fun h0 ↦ absurd h0 h0_not_S, by omega⟩
    · rw [hmemS_iff (by omega)]; omega
  have hT'_j₀ : T' j₀ = ∅ := by
    ext x; dsimp only [T', T]
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro (rfl | rfl)
    · exact not_not.mpr ((hmemS_iff hj₀_lt).mpr (Or.inl rfl))
    · exact not_not.mpr ((hf_succ_memS hj₀_lt).mpr (Or.inr rfl))
  have hT'_pred : T' (j₀ - 1) = {f (j₀ - 1)} := by
    have h1 : f (j₀ - 1) ∉ S := by rw [hmemS_iff (by omega)]; omega
    have h2 : f (j₀ - 1 + 1) ∈ S := (hf_succ_memS (by omega)).mpr (Or.inl rfl)
    ext x; dsimp only [T', T]
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hxs⟩ ↦ hx.elim id (fun h ↦ absurd (h ▸ h2) hxs), fun h ↦ ⟨Or.inl h, h ▸ h1⟩⟩
  have hT'_succ : T' (j₀ + 1) = {f (j₀ + 2)} := by
    have h1 : f (j₀ + 1) ∈ S := (hmemS_iff (by omega)).mpr (Or.inr rfl)
    have h2 : f (j₀ + 1 + 1) ∉ S := by rw [hf_succ_memS (by omega)]; omega
    ext x; dsimp only [T', T]
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hxs⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ h1) hxs) id, fun h ↦ ⟨Or.inr h, h ▸ h2⟩⟩
  have hT'_pair : ∀ {j : ℕ}, j < n → j ≠ j₀ - 1 → j ≠ j₀ → j ≠ j₀ + 1 →
      T' j = {f j, f (j + 1)} := fun {j} hj h1 h2 h3 ↦ by
    have hm1 : f j ∉ S := by rw [hmemS_iff hj]; omega
    have hm2 : f (j + 1) ∉ S := by rw [hf_succ_memS hj]; omega
    ext x; dsimp only [T', T]
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨And.left, fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hm1⟩) (fun h ↦ ⟨Or.inr h, h ▸ hm2⟩)⟩
  have hT'_not_singleton : ∀ {j : ℕ}, j < n → j ≠ j₀ - 1 → j ≠ j₀ → j ≠ j₀ + 1 →
      ∀ c : ZMod n, T' j ≠ {c} := fun {j} hj h1 h2 h3 c hc ↦ by
    rw [hT'_pair hj h1 h2 h3] at hc
    have hm1 : f j = c := Set.mem_singleton_iff.mp (hc ▸ Set.mem_insert _ _)
    have hm2 : f (j + 1) = c := Set.mem_singleton_iff.mp (hc ▸ Set.mem_insert_of_mem _ rfl)
    exact hf_ne_succ j (hm1.trans hm2.symm)
  have hT'_ne_empty : ∀ {j : ℕ}, j < n → j ≠ j₀ → T' j ≠ ∅ := fun {j} hj hne ↦ by
    by_cases h1 : j = j₀ - 1
    · subst h1; rw [hT'_pred]; exact Set.singleton_ne_empty _
    · by_cases h2 : j = j₀ + 1
      · subst h2; rw [hT'_succ]; exact Set.singleton_ne_empty _
      · rw [hT'_pair hj h1 hne h2]
        exact fun h ↦ Set.notMem_empty (f j) (h ▸ Set.mem_insert _ _)
  have hpred_ne_succ : f (j₀ - 1) ≠ f (j₀ + 2) := fun hfeq ↦ by
    have hdiff : f (j₀ + 2) - f (j₀ - 1) = (3 : ZMod n) * u := by
      dsimp only [f]; rw [Nat.cast_sub hj₀_ge, Nat.cast_one]; push_cast; ring
    have h3u : (3 : ZMod n) * u = 0 := by rw [← hdiff, hfeq, sub_self]
    have h3 : (3 : ZMod n) = 0 := by
      simpa only [mul_assoc, hu_mul, mul_one, zero_mul] using congrArg (fun z ↦ z * uInv) h3u
    exact hne0_of_lt (m := 3) (by omega) (by omega) h3
  have hT'_inj : ∀ {j k : ℕ}, j < n → k < n → T' j = T' k → j = k := fun {j k} hj hk hjk ↦ by
    by_cases hj0 : j = j₀
    · subst hj0; rw [hT'_j₀] at hjk; by_contra hne; exact hT'_ne_empty hk (Ne.symm hne) hjk.symm
    · by_cases hk0 : k = j₀
      · subst hk0; rw [hT'_j₀] at hjk; exact absurd hjk (hT'_ne_empty hj hj0)
      · by_cases hj1 : j = j₀ - 1
        · subst hj1; rw [hT'_pred] at hjk
          by_cases hk1 : k = j₀ - 1
          · exact hk1.symm
          · by_cases hk2 : k = j₀ + 1
            · subst hk2; rw [hT'_succ] at hjk
              exact absurd (Set.singleton_eq_singleton_iff.mp hjk) hpred_ne_succ
            · exact absurd hjk.symm (hT'_not_singleton hk hk1 hk0 hk2 _)
        · by_cases hj2 : j = j₀ + 1
          · subst hj2; rw [hT'_succ] at hjk
            by_cases hk1 : k = j₀ - 1
            · subst hk1; rw [hT'_pred] at hjk
              exact absurd (Set.singleton_eq_singleton_iff.mp hjk).symm hpred_ne_succ
            · by_cases hk2 : k = j₀ + 1
              · exact hk2.symm
              · exact absurd hjk.symm (hT'_not_singleton hk hk1 hk0 hk2 _)
          · by_cases hk1 : k = j₀ - 1
            · subst hk1; rw [hT'_pred] at hjk; exact absurd hjk (hT'_not_singleton hj hj1 hj0 hj2 _)
            · by_cases hk2 : k = j₀ + 1
              · subst hk2; rw [hT'_succ] at hjk
                exact absurd hjk (hT'_not_singleton hj hj1 hj0 hj2 _)
              · rw [hT'_pair hj hj1 hj0 hj2, hT'_pair hk hk1 hk0 hk2] at hjk
                rcases (hjk ▸ Set.mem_insert (f j) _ : f j ∈ ({f k, f (k + 1)} : Set (ZMod n)))
                  with h1 | h1
                · exact hf_inj hj hk h1
                · rcases (hjk ▸ Set.mem_insert_of_mem _ rfl :
                      f (j + 1) ∈ ({f k, f (k + 1)} : Set (ZMod n))) with h2 | h2
                  · exfalso
                    have h2u : (2 : ZMod n) * u = 0 := by
                      have hsum : (f (k + 1) - f k) + (f (j + 1) - f j) = 0 := by
                        rw [h1, h2]; abel
                      rw [show f (k + 1) - f k = u by rw [hf_succ]; abel,
                        show f (j + 1) - f j = u by rw [hf_succ]; abel] at hsum
                      simpa only [two_mul] using hsum
                    exact hne0_of_lt (m := 2) (by omega) (by omega) (by
                      have h' := congrArg (fun z ↦ z * uInv) h2u
                      simpa only [mul_assoc, hu_mul, mul_one, zero_mul, Nat.cast_ofNat] using h')
                  · exact absurd (h1.trans h2.symm) (hf_ne_succ j)
  have h0_mem_T' : ∀ {j : ℕ}, j < n → ((0 : ZMod n) ∈ T' j ↔ j = 0 ∨ j = n - 1) := fun {j} hj ↦ by
    dsimp only [T', T]; rw [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h, _⟩
      · exact Or.inl (hf_inj (by omega) hj (hf_zero.trans h)).symm
      · right; by_contra hjn
        have := hf_inj (by omega) (by omega) (hf_zero.trans h); omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inl hf_zero.symm, h0_not_S⟩
      · exact ⟨Or.inr (by rw [show n - 1 + 1 = n by omega, hf_n]), h0_not_S⟩
  have hfk_mem_T' : ∀ {k j : ℕ}, 0 < k → k < n → k ≠ j₀ → k ≠ j₀ + 1 → j < n →
      (f k ∈ T' j ↔ j = k - 1 ∨ j = k) := fun {k j} hk0 hkn hkj0 hkj1 hj ↦ by
    have hfkS : f k ∉ S := by rw [hmemS_iff hkn]; omega
    dsimp only [T', T]; rw [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h, _⟩
      · exact Or.inr (hf_inj hkn hj h).symm
      · left; by_cases hjn : j = n - 1
        · subst hjn; rw [show n - 1 + 1 = n by omega, hf_n, ← hf_zero] at h
          have := hf_inj hkn (by omega) h; omega
        · have := hf_inj hkn (by omega) h; omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (by rw [show k - 1 + 1 = k by omega]), hfkS⟩
      · exact ⟨Or.inl rfl, hfkS⟩
  have hfix_outside_S : ∀ {ρ : symo (ZMod n)}, ρ ∈ autMag τ →
      (∀ c : ZMod n, c ∉ S → ρ.1 c = c) → ρ = 1 := fun {ρ} hρ hfix ↦ by
    have hρa : ρ.1 (-a) = -a ∨ ρ.1 (-a) = -b := by
      have hm : ρ.1 (-a) ∈ S :=
        (apply_mem_suppSet_tauTilde_iff hρ (-a)).mpr (show -a ∈ S by rw [hS]; exact Or.inl rfl)
      simpa only [hS, Set.mem_insert_iff, Set.mem_singleton_iff] using hm
    have hρb : ρ.1 (-b) = -a ∨ ρ.1 (-b) = -b := by
      have hm : ρ.1 (-b) ∈ S :=
        (apply_mem_suppSet_tauTilde_iff hρ (-b)).mpr (show -b ∈ S by rw [hS]; exact Or.inr rfl)
      simpa only [hS, Set.mem_insert_iff, Set.mem_singleton_iff] using hm
    rcases hρa with hρa | hρa
    · ext c
      by_cases hc : c ∈ S
      · rw [hS] at hc; rcases hc with rfl | rfl
        · exact hρa
        · rcases hρb with hρb | hρb
          · exact absurd (neg_inj.mp (ρ.1.injective (hρa.trans hρb.symm))) hab
          · exact hρb
      · exact hfix c hc
    · exfalso
      have hρ_eq : ρ = tauTilde τ := by
        ext c
        by_cases hc : c ∈ S
        · rw [hS] at hc; rcases hc with rfl | rfl
          · rw [hρa, tauTilde_apply, swapSymo_apply, neg_neg, Equiv.swap_apply_left]
          · rcases hρb with hρb | hρb
            · rw [hρb, tauTilde_apply, swapSymo_apply, neg_neg, Equiv.swap_apply_right]
            · exact absurd (neg_inj.mp (ρ.1.injective (hρa.trans hρb.symm))) hab
        · rw [hfix c hc]; exact (not_not.mp (mem_suppSet_iff.not.mp hc)).symm
      exact tauTilde_not_mem_autMag_swap hn ha hb hab hu hb2a (hρ_eq ▸ hρ)
  obtain ⟨j0', hj0'_lt, hσ0⟩ := himage_T' 0
  obtain ⟨jn', hjn'_lt, hσn⟩ := himage_T' (n - 1)
  have hj0'_cases : j0' = 0 ∨ j0' = n - 1 :=
    (h0_mem_T' hj0'_lt).mp (hσ0 ▸ ⟨0, (h0_mem_T' (by omega)).mpr (Or.inl rfl), symo_apply_zero σ⟩)
  have hjn'_cases : jn' = 0 ∨ jn' = n - 1 :=
    (h0_mem_T' hjn'_lt).mp (hσn ▸ ⟨0, (h0_mem_T' (by omega)).mpr (Or.inr rfl), symo_apply_zero σ⟩)
  have hj0n_ne : j0' ≠ jn' := fun heq ↦ by
    have h0eq : (0 : ℕ) = n - 1 := hT'_inj (by omega) (by omega)
      ((Set.image_eq_image σ.1.injective).mp (hσ0.trans (heq ▸ hσn.symm)))
    omega
  rcases hj0'_cases with rfl | rfl
  · -- Case 1: `σ` fixes both `T' 0` and `T' (n - 1)`
    rw [show jn' = n - 1 by rcases hjn'_cases with rfl | rfl <;> omega] at hσn
    have hasc : ∀ k : ℕ, k ≤ j₀ - 1 → σ.1 '' T' k = T' k ∧ σ.1 (f k) = f k := by
      intro k; induction k with
      | zero => intro _; exact ⟨hσ0, by rw [hf_zero, symo_apply_zero]⟩
      | succ k ih =>
        intro hk
        obtain ⟨hTk, hfk⟩ := ih (by omega)
        have hT'k := hT'_pair (j := k) (by omega) (by omega) (by omega) (by omega)
        have hfk1 : σ.1 (f (k + 1)) = f (k + 1) := by
          have hmem : σ.1 (f (k + 1)) ∈ ({f k, f (k + 1)} : Set (ZMod n)) :=
            hT'k ▸ hTk ▸ ⟨f (k + 1), by rw [hT'k]; exact Or.inr rfl, rfl⟩
          exact hmem.elim (fun h1 ↦ absurd (σ.1.injective (hfk.trans h1.symm)) (hf_ne_succ k)) id
        obtain ⟨j', hj'_lt, hσk1⟩ := himage_T' (k + 1)
        have hmem' : f (k + 1) ∈ T' j' := hσk1 ▸ hfk1 ▸ ⟨f (k + 1),
          (hfk_mem_T' (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (Or.inr rfl), rfl⟩
        rcases (hfk_mem_T' (by omega) (by omega) (by omega) (by omega) hj'_lt).mp hmem' with h1 | h1
        · exfalso; rw [show j' = k by omega, ← hTk] at hσk1
          have := hT'_inj (by omega) (by omega) ((Set.image_eq_image σ.1.injective).mp hσk1); omega
        · exact ⟨h1 ▸ hσk1, hfk1⟩
    have hdesc : ∀ d : ℕ, j₀ + 1 ≤ n - 1 - d →
        σ.1 '' T' (n - 1 - d) = T' (n - 1 - d) ∧ σ.1 (f (n - 1 - d + 1)) = f (n - 1 - d + 1) := by
      intro d; induction d with
      | zero =>
        intro _; exact ⟨hσn, by rw [show n - 1 - 0 + 1 = n by omega, hf_n, symo_apply_zero]⟩
      | succ d ih =>
        intro hd
        set m := n - 1 - d; set m' := n - 1 - (d + 1)
        obtain ⟨hTm, hfm1⟩ := ih (by omega)
        have hT'm := hT'_pair (j := m) (by omega) (by omega) (by omega) (by omega)
        have hfm : σ.1 (f m) = f m := by
          have hmem : σ.1 (f m) ∈ ({f m, f (m + 1)} : Set (ZMod n)) :=
            hT'm ▸ hTm ▸ ⟨f m, by rw [hT'm]; exact Or.inl rfl, rfl⟩
          exact hmem.elim id (fun h1 ↦ absurd (σ.1.injective (h1.trans hfm1.symm)) (hf_ne_succ m))
        obtain ⟨j', hj'_lt, hσm'⟩ := himage_T' m'
        have hmem' : f m ∈ T' j' := hσm' ▸ hfm ▸ ⟨f m,
          (hfk_mem_T' (by omega) (by omega) (by omega) (by omega) (by omega)).mpr
            (Or.inl (by omega)), rfl⟩
        rcases (hfk_mem_T' (by omega) (by omega) (by omega) (by omega) hj'_lt).mp hmem' with h1 | h1
        · exact ⟨(show j' = m' by omega) ▸ hσm', (show m = m' + 1 by omega) ▸ hfm⟩
        · exfalso; rw [h1, ← hTm] at hσm'
          have := hT'_inj (by omega) (by omega) ((Set.image_eq_image σ.1.injective).mp hσm'); omega
    have hσ1 : σ = 1 := hfix_outside_S hσ fun c hc ↦ by
      set k := idx c
      have hk_lt : k < n := hidx_lt c
      have hfk : f k = c := hf_idx c
      have hkne : k ≠ j₀ ∧ k ≠ j₀ + 1 := by
        rw [← hfk, hmemS_iff hk_lt] at hc; tauto
      rw [← hfk]
      by_cases hkle : k ≤ j₀ - 1
      · exact (hasc k hkle).2
      · have hstep := (hdesc (n - k) (by omega)).2
        rwa [show n - 1 - (n - k) + 1 = k by omega] at hstep
    split_ifs
    · exact Or.inl hσ1
    · exact hσ1
  · -- Case 2: `σ` swaps `T' 0` and `T' (n - 1)`
    rw [show jn' = 0 by rcases hjn'_cases with rfl | rfl <;> omega] at hσn
    have hind : ∀ k : ℕ, k ≤ j₀ - 1 →
        j₀ + 1 ≤ n - 1 - k ∧
        (σ.1 (f k) = -f k ∧ σ.1 (-f k) = f k) ∧
        (σ.1 '' T' k = T' (n - 1 - k) ∧ σ.1 '' T' (n - 1 - k) = T' k) := by
      intro k; induction k with
      | zero => intro _; exact ⟨by omega, ⟨by simp [hf_zero], by simp [hf_zero]⟩, ⟨hσ0, hσn⟩⟩
      | succ k ih =>
        intro hk
        obtain ⟨hbd, ⟨hfk1, hfk2⟩, ⟨hTk1, hTk2⟩⟩ := ih (by omega)
        have hT'k := hT'_pair (j := k) (by omega) (by omega) (by omega) (by omega)
        have hne_succ : n - 1 - k ≠ j₀ + 1 := fun heq ↦ by
          rw [heq, hT'_succ] at hTk1
          have hm1 : σ.1 (f k) = f (j₀ + 2) := Set.mem_singleton_iff.mp
            (hTk1 ▸ ⟨f k, by rw [hT'k]; exact Or.inl rfl, rfl⟩)
          have hm2 : σ.1 (f (k + 1)) = f (j₀ + 2) := Set.mem_singleton_iff.mp
            (hTk1 ▸ ⟨f (k + 1), by rw [hT'k]; exact Or.inr rfl, rfl⟩)
          exact hf_ne_succ k (σ.1.injective (hm1.trans hm2.symm))
        have hfeq : f (n - 1 - k) = -f (k + 1) := by
          rw [show n - 1 - k = n - (k + 1) by omega, hf_sub (by omega)]
        have hT'nk : T' (n - 1 - k) = {-f (k + 1), -f k} := by
          rw [hT'_pair (by omega) (by omega) (by omega) hne_succ, hfeq,
            show n - 1 - k + 1 = n - k by omega, hf_sub (by omega)]
        have hfk1' : σ.1 (f (k + 1)) = -f (k + 1) := by
          have hmem : σ.1 (f (k + 1)) ∈ ({-f (k + 1), -f k} : Set (ZMod n)) :=
            hT'nk ▸ hTk1 ▸ ⟨f (k + 1), by rw [hT'k]; exact Or.inr rfl, rfl⟩
          exact hmem.elim id (fun h1 ↦ absurd (σ.1.injective (hfk1.trans h1.symm)) (hf_ne_succ k))
        have hfk2' : σ.1 (-f (k + 1)) = f (k + 1) := by
          have hmem : σ.1 (-f (k + 1)) ∈ ({f k, f (k + 1)} : Set (ZMod n)) :=
            hT'k ▸ hTk2 ▸ ⟨-f (k + 1), by rw [hT'nk]; exact Or.inl rfl, rfl⟩
          exact hmem.elim
            (fun h1 ↦ absurd (neg_inj.mp (σ.1.injective (h1.trans hfk2.symm))).symm (hf_ne_succ k))
            id
        obtain ⟨j1, hj1_lt, hσk1⟩ := himage_T' (k + 1)
        have hmem1 : f (n - 1 - k) ∈ T' j1 := by
          rw [hfeq, ← hσk1, ← hfk1']
          exact ⟨f (k + 1), (hfk_mem_T' (by omega) (by omega) (by omega) (by omega)
            (by omega)).mpr (Or.inr rfl), rfl⟩
        have hj1_eq : j1 = n - 1 - (k + 1) := by
          rcases (hfk_mem_T' (by omega) (by omega) (by omega) (by omega) hj1_lt).mp hmem1
            with h1 | h1
          · omega
          · exfalso; rw [h1, ← hTk1] at hσk1
            have := hT'_inj (by omega) (by omega) ((Set.image_eq_image σ.1.injective).mp hσk1)
            omega
        obtain ⟨j2, hj2_lt, hσnk1⟩ := himage_T' (n - 1 - (k + 1))
        have hmem2 : f (k + 1) ∈ T' j2 := by
          rw [← hσnk1, ← hfk2']
          refine ⟨-f (k + 1), ?_, rfl⟩
          rw [← hfeq]
          exact (hfk_mem_T' (by omega) (by omega) (by omega) (by omega) (by omega)).mpr
            (Or.inl (by omega))
        have hj2_eq : j2 = k + 1 := by
          rcases (hfk_mem_T' (by omega) (by omega) (by omega) (by omega) hj2_lt).mp hmem2
            with h1 | h1
          · exfalso; rw [show j2 = k by omega, ← hTk2] at hσnk1
            have := hT'_inj (by omega) (by omega) ((Set.image_eq_image σ.1.injective).mp hσnk1)
            omega
          · exact h1
        exact ⟨by omega, ⟨hfk1', hfk2'⟩, ⟨hj1_eq ▸ hσk1, hj2_eq ▸ hσnk1⟩⟩
    obtain ⟨hbd_last, _, hTk_last, _⟩ := hind (j₀ - 1) le_rfl
    rw [show n - 1 - (j₀ - 1) = n - j₀ by omega] at hbd_last hTk_last
    have hnj0 : n - j₀ = j₀ + 1 := by
      by_contra hne
      exact hT'_not_singleton (by omega) (by omega) (by omega) hne (σ.1 (f (j₀ - 1)))
        (by rw [← hTk_last, hT'_pred, Set.image_singleton])
    have hn_eq : n = 2 * j₀ + 1 := by omega
    have hba : b = -a := by
      have hsum : -(a + b) = 0 := by
        rw [show -(a + b) = f j₀ + f (j₀ + 1) by rw [hf_j₀, hf_j₀_succ]; abel]
        dsimp only [f]
        rw [show (j₀ : ZMod n) * u + ((j₀ + 1 : ℕ) : ZMod n) * u =
            ((2 * j₀ + 1 : ℕ) : ZMod n) * u by push_cast; ring,
          ← hn_eq, ZMod.natCast_self, zero_mul]
      exact eq_neg_of_add_eq_zero_right (neg_eq_zero.mp hsum)
    simp only [hba, ↓reduceIte]
    have hρ_mem : σ * negSymo (ZMod n) ∈ autMag τ :=
      (autMag τ).mul_mem hσ (negSymo_mem_autMag_swap ha hb hba)
    have hρ1 : σ * negSymo (ZMod n) = 1 := hfix_outside_S hρ_mem fun c hc ↦ by
      have hnc : -c ∉ S := by
        rw [hS, hba] at hc ⊢
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_neg, neg_inj,
          neg_eq_iff_eq_neg, or_comm] using hc
      set m := idx (-c)
      have hm_lt : m < n := hidx_lt (-c)
      have hfm : f m = -c := hf_idx (-c)
      have hmne : m ≠ j₀ ∧ m ≠ j₀ + 1 := by
        rw [← hfm, hmemS_iff hm_lt] at hnc; tauto
      simp only [symo_mul_apply, negSymo_apply, ← hfm]
      by_cases hmle : m ≤ j₀ - 1
      · rw [(hind m hmle).2.1.1, hfm, neg_neg]
      · have hsub : f m = -f (n - m) := by
          have := hf_sub (k := n - m) (by omega)
          rwa [show n - (n - m) = m by omega] at this
        rw [hsub, (hind (n - m) (by omega)).2.1.2, ← neg_neg (f (n - m)), ← hsub, hfm, neg_neg]
    right
    simpa only [mul_assoc, negSymo_mul_self, mul_one, one_mul] using
      congrArg (fun g ↦ g * negSymo (ZMod n)) hρ1

/-- Unit-based elementwise form of Theorem 3.2: for $n > 2$ and nonzero distinct $a, b \in
\mathrm{ZMod}\,n$ with $b - a$ a unit, $\mathrm{Aut}_{\mathrm{mag}}(\mathrm{ZMod}\,n, (a\;b))$
equals $\{\mathrm{id}\}$ if $b \neq -a$ and $\{\mathrm{id}, \mathrm{inv}\}$ if $b = -a$. -/
theorem mem_autMag_swap_iff_of_isUnit {n : ℕ} (hn : 2 < n) {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hu : IsUnit (b - a)) (σ : symo (ZMod n)) :
    σ ∈ autMag (swapSymo ha hb) ↔ if b = -a then σ = 1 ∨ σ = negSymo (ZMod n) else σ = 1 := by
  by_cases hn3 : n = 3
  · subst hn3; exact autMag_swap_zmod3 ha hb hab σ
  · have hn' : 3 < n := by omega
    have : NeZero n := ⟨by omega⟩
    constructor
    · intro hσ
      by_cases hb2a : b ≠ 2 * a
      · exact mem_autMag_swap_aux hn' ha hb hab hu hb2a σ hσ
      · push Not at hb2a
        have ha2b : a ≠ 2 * b := fun ha2b ↦ by
          have h3 : (3 : ZMod n) * (b - a) = 0 := by
            rw [show (3 : ZMod n) * (b - a) = (b + 2 * b) - (a + 2 * a) by ring, ← ha2b, ← hb2a]
            abel
          have hdvd : n ∣ 3 :=
            (ZMod.natCast_eq_zero_iff 3 n).mp (by simpa using hu.mul_left_eq_zero.mp h3)
          have := Nat.le_of_dvd (by omega) hdvd; omega
        have hu' : IsUnit (a - b) := by rw [show a - b = -(b - a) by abel]; exact hu.neg
        have hσ' : σ ∈ autMag (swapSymo hb ha) := by rwa [swapSymo_comm hb ha]
        have hres := mem_autMag_swap_aux hn' hb ha hab.symm hu' ha2b σ hσ'
        have heq_iff : a = -b ↔ b = -a := ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
        simpa only [heq_iff] using hres
    · intro h
      split_ifs at h with hba
      · rcases h with rfl | rfl
        · exact (autMag _).one_mem
        · exact negSymo_mem_autMag_swap ha hb hba
      · subst h; exact (autMag _).one_mem

/-- Theorem 3.2 (elementwise form, Equation (3.1)): for $n > 2$ and nonzero distinct
$a, b \in \mathrm{ZMod}\,n$ with $\gcd((b - a).\mathrm{val}, n) = 1$,
$\sigma \in \mathrm{Aut}_{\mathrm{mag}}(\mathrm{ZMod}\,n, (a\;b))$ if and only if
$\sigma = 1$ (when $b \neq -a$) or $\sigma \in \{1, \mathrm{inv}\}$ (when $b = -a$). -/
theorem mem_autMag_swap_iff {n : ℕ} (hn : 2 < n) {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hcop : Nat.Coprime (b - a).val n)
    (σ : symo (ZMod n)) :
    σ ∈ autMag (swapSymo ha hb) ↔ if b = -a then σ = 1 ∨ σ = negSymo (ZMod n) else σ = 1 :=
  mem_autMag_swap_iff_of_isUnit hn ha hb hab ((isUnit_iff_coprime_val (by omega) _).mpr hcop) σ

/-- Unit-based carrier-set form of Theorem 3.2. -/
theorem autMag_swap_eq_of_isUnit {n : ℕ} (hn : 2 < n) {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hu : IsUnit (b - a)) :
    (autMag (swapSymo ha hb) : Set (symo (ZMod n))) =
      if b = -a then {1, negSymo (ZMod n)} else {1} := by
  ext σ
  rw [SetLike.mem_coe, mem_autMag_swap_iff_of_isUnit hn ha hb hab hu σ]
  split_ifs <;> simp

/-- Theorem 3.2 (carrier-set form, Equation (3.1)): for $n > 2$ and a transposition
$\tau = (a\;b) \in \mathrm{Sym}_0(\mathrm{ZMod}\,n)$ with $\gcd((b - a).\mathrm{val}, n) = 1$,
$\mathrm{Aut}_{\mathrm{mag}}(\mathrm{ZMod}\,n, \tau) = \{1\}$ if $b \neq -a$ and
$\{1, \mathrm{inv}\}$ if $b = -a$. -/
theorem autMag_swap_eq {n : ℕ} (hn : 2 < n) {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hcop : Nat.Coprime (b - a).val n) :
    (autMag (swapSymo ha hb) : Set (symo (ZMod n))) =
      if b = -a then {1, negSymo (ZMod n)} else {1} :=
  autMag_swap_eq_of_isUnit hn ha hb hab ((isUnit_iff_coprime_val (by omega) _).mpr hcop)

/-- Corollary of Theorem 3.2: when $b \neq -a$, $\mathrm{Aut}_{\mathrm{mag}}(\mathrm{ZMod}\,n,
(a\;b))$ is trivial. -/
theorem autMag_swap_eq_bot_of_ne_neg {n : ℕ} (hn : 2 < n) {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hcop : Nat.Coprime (b - a).val n) (hne : b ≠ -a) :
    autMag (swapSymo ha hb) = ⊥ := by
  ext σ
  rw [mem_autMag_swap_iff hn ha hb hab hcop σ, Subgroup.mem_bot]
  simp only [hne, ↓reduceIte]

/-- Corollary of Theorem 3.2: when $b = -a$, $\mathrm{Aut}_{\mathrm{mag}}(\mathrm{ZMod}\,n,
(a\;b))$ consists precisely of $\mathrm{id}$ and $\mathrm{inv}$. -/
theorem autMag_swap_eq_of_eq_neg {n : ℕ} (hn : 2 < n) {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hcop : Nat.Coprime (b - a).val n) (heq : b = -a)
    (σ : symo (ZMod n)) :
    σ ∈ autMag (swapSymo ha hb) ↔ σ = 1 ∨ σ = negSymo (ZMod n) := by
  rw [mem_autMag_swap_iff hn ha hb hab hcop σ]
  simp only [heq, ↓reduceIte]

/-- Every magma automorphism of $(\mathrm{ZMod}\,n, (a\;b))$ is an additive group automorphism
when $n > 2$ and $b - a$ is a unit (consequence of Theorem 3.2). -/
theorem autMag_swap_le_addAutSubgroup_of_isUnit {n : ℕ} (hn : 2 < n) {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hu : IsUnit (b - a)) :
    autMag (swapSymo ha hb) ≤ addAutSubgroup (ZMod n) := by
  intro σ hσ
  have h := (mem_autMag_swap_iff_of_isUnit hn ha hb hab hu σ).mp hσ
  split_ifs at h
  · rcases h with rfl | rfl
    · exact (addAutSubgroup _).one_mem
    · exact negSymo_mem_addAutSubgroup
  · subst h; exact (addAutSubgroup _).one_mem

/-- Theorem 3.2 (second part, unit form): Conjecture 1.2 holds for $(\mathrm{ZMod}\,n, (a\;b))$
whenever $n > 2$ and $b - a$ is a unit. -/
theorem conjectureHoldsForPair_swap_of_isUnit {n : ℕ} (hn : 2 < n) {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hu : IsUnit (b - a)) :
    ConjectureHoldsForPair (swapSymo ha hb) := by
  have : Fact (1 < n) := ⟨by omega⟩
  rw [conjectureHoldsForPair_iff]
  intro σ hσ
  right
  rw [socle_eq_top_iff.mpr (autMag_swap_le_addAutSubgroup_of_isUnit hn ha hb hab hu hσ)]
  intro hbot
  have h1 : (1 : ZMod n) ∈ (⊥ : AddSubgroup (ZMod n)) := hbot ▸ AddSubgroup.mem_top (1 : ZMod n)
  exact one_ne_zero (AddSubgroup.mem_bot.mp h1)

/-- Theorem 3.2 (second part): Conjecture 1.2 holds for $(\mathrm{ZMod}\,n, (a\;b))$ whenever
$n > 2$ and $\gcd((b - a).\mathrm{val}, n) = 1$. -/
theorem conjectureHoldsForPair_swap {n : ℕ} (hn : 2 < n) {a b : ZMod n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hcop : Nat.Coprime (b - a).val n) :
    ConjectureHoldsForPair (swapSymo ha hb) :=
  conjectureHoldsForPair_swap_of_isUnit hn ha hb hab
    ((isUnit_iff_coprime_val (by omega) _).mpr hcop)

/-- Prime-order specialization of Theorem 3.2 (Section 3 introduction): Conjecture 1.2 holds for
every transposition on $\mathrm{ZMod}\,p$ with $p$ prime. -/
theorem conjectureHoldsForPair_swap_prime {p : ℕ} (hp : Nat.Prime p) {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ConjectureHoldsForPair (swapSymo ha hb) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 < p := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exfalso
      have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := fun x hx ↦ by
        have hlt := x.val_lt
        have h0 : x.val ≠ 0 := fun h ↦ hx (by rw [← ZMod.natCast_zmod_val x, h]; rfl)
        rw [← ZMod.natCast_zmod_val x, show x.val = 1 by omega]; rfl
      exact hab ((h1 a ha).trans (h1 b hb).symm)
    · have := hp.two_le; omega
  have hcop : Nat.Coprime (b - a).val p := by
    have hlt := (b - a).val_lt
    have hpos : 0 < (b - a).val := by
      by_contra h
      have h0 : (b - a).val = 0 := by omega
      have hba0 : b - a = 0 := by rw [← ZMod.natCast_zmod_val (b - a), h0, Nat.cast_zero]
      exact hab (sub_eq_zero.mp hba0).symm
    exact (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd hpos hdvd; omega).symm
  exact conjectureHoldsForPair_swap hp2 ha hb hab hcop

end TranspositionsZMod

end Papers.arxiv_2609_20028
