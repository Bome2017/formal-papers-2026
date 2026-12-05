module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Ochem, "Half-flips are 5-avoidable",
   arXiv:2605.18811, https://arxiv.org/abs/2605.18811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18811.Defs

/-!
# Uniform-Morphism Synchronization and Half-Flip Descent (`arXiv:2605.18811`)

This module formalizes the uniform-morphism synchronization and period-descent engine from
Pascal Ochem, *Half-flips are 5-avoidable* (`arXiv:2605.18811`), proved unconditionally under
standard Lean axioms:

- **Synchronization congruence and odd-modulus divisibility**: if `u v` and `v u` occur in a
  right-infinite word `W` with `|u| = |v| = p`, and all occurrences of `u` (respectively `v`)
  start at the same residue modulo an odd integer `q`, then `q ∣ p` and both occurrences `u v` and
  `v u` start at the same residue modulo `q`.
- **Uniform block decomposition**: for any `q`-uniform block map `f : α → Fin q → β` with
  injective letter blocks, any length-`(q * m)` slice starting at `q * a + r` (`0 ≤ r < q`,
  `1 ≤ m`) splits canonically into the length-`(q - r)` suffix of `f(w(a))`, the full expansion
  of `w[a + 1 .. a + m - 1]`, and the length-`r` prefix of `f(w(a + m))`.
- **Prefix (right-extension) and suffix (left-extension) half-flip descent**: when `r ≥ α_len`
  (respectively `q - r ≥ β_len`) and length-`α_len` prefixes (respectively length-`β_len`
  suffixes) uniquely determine right (respectively left) factor extensions of nonempty factors in
  `w`, a period-`(q * m)` half-flip in `applyUniform hq f w` with `2 ≤ m` descends to a period-`m`
  half-flip in `w`.
- **Combined `α_len + β_len ≤ q + 1` descent**: combining odd-`q` synchronization with the tight
  threshold split `r ≥ α_len` vs. `r < α_len ⟹ q - r ≥ β_len` yields both `q ∣ p` and a period-
  `(p / q)` half-flip in `w`, covering Section 2 (`q = 95, α = 68, β = 20`) and Section 3
  (`q = 7, α = 4, β = 4`).

## Main declarations

- `Papers.arxiv_2605_18811.dvd_period_and_mod_eq_of_sync`
- `Papers.arxiv_2605_18811.expandUniform_injective`
- `Papers.arxiv_2605_18811.infSlice_applyUniform_decomp`
- `Papers.arxiv_2605_18811.hasHalfFlipOfPeriod_of_applyUniform_prefix`
- `Papers.arxiv_2605_18811.hasHalfFlipOfPeriod_of_applyUniform_suffix`
- `Papers.arxiv_2605_18811.hasHalfFlipOfPeriod_of_applyUniform`

## Source correspondence

Corresponds to `main.tex`:
- Section 2 & Section 3 (`main.tex:87–95, 167–168`): `dvd_period_and_mod_eq_of_sync`.
- Section 2 (`main.tex:96–98`): `expandUniform_injective`, `infSlice_applyUniform_decomp`.
- Section 2 (`main.tex:100–118`): `hasHalfFlipOfPeriod_of_applyUniform_prefix`.
- Section 2 (`main.tex:119–131`): `hasHalfFlipOfPeriod_of_applyUniform_suffix`.
- Section 3 (`main.tex:175–180`): `hasHalfFlipOfPeriod_of_applyUniform`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_18811

/-! ### Odd-Modulus Synchronization Congruence -/

private lemma eq_zero_of_add_mod_eq_left {a b q : ℕ} (hb : b < q)
    (h : (a + b) % q = a) : b = 0 := by
  have hdiv := Nat.div_add_mod (a + b) q
  rw [h] at hdiv
  generalize (a + b) / q = k at hdiv
  have hmul : q * k = b := by omega
  rcases eq_or_ne k 0 with rfl | hkne
  · rw [Nat.mul_zero] at hmul; exact hmul.symm
  · have hge : q * 1 ≤ q * k := Nat.mul_le_mul_left q (Nat.pos_of_ne_zero hkne)
    omega

private lemma dvd_of_odd_of_two_mul_mod_eq_zero {q p : ℕ} (hq_odd : q % 2 = 1)
    (h2p : (2 * p) % q = 0) : q ∣ p := by
  have hq_pos : 0 < q := by omega
  let r := p % q
  have hr_lt : r < q := Nat.mod_lt p hq_pos
  have hrr_mod : (r + r) % q = 0 := by
    dsimp [r]; rw [← Nat.add_mod, ← Nat.two_mul]; exact h2p
  have hdiv := Nat.div_add_mod (r + r) q
  rw [hrr_mod, Nat.add_zero] at hdiv
  generalize (r + r) / q = k at hdiv
  rcases eq_or_ne k 0 with rfl | hkne
  · rw [Nat.mul_zero] at hdiv
    exact Nat.dvd_of_mod_eq_zero (by omega : p % q = 0)
  · rcases eq_or_ne k 1 with rfl | hkge2
    · rw [Nat.mul_one] at hdiv; omega
    · have hge : q * 2 ≤ q * k := Nat.mul_le_mul_left q (by omega)
      omega

/-- If `u ++ v` occurs at index `i₁` and `v ++ u` occurs at index `i₂` in `W` with
`u.length = v.length = p`, and all occurrences of `u` (respectively `v`) start at the same residue
modulo an odd integer `q`, then `q ∣ p` and `i₁ % q = i₂ % q`. -/
theorem dvd_period_and_mod_eq_of_sync {β : Type*} {q p : ℕ} (hq_odd : q % 2 = 1)
    {W : ℕ → β} {u v : List β} (hu_len : u.length = p) (hv_len : v.length = p)
    {i₁ i₂ : ℕ}
    (huv : List.infSlice W i₁ (2 * p) = u ++ v)
    (hvu : List.infSlice W i₂ (2 * p) = v ++ u)
    (hsync_u : ∀ x y : ℕ, List.infSlice W x p = u → List.infSlice W y p = u → x % q = y % q)
    (hsync_v : ∀ x y : ℕ, List.infSlice W x p = v → List.infSlice W y p = v → x % q = y % q) :
    q ∣ p ∧ i₁ % q = i₂ % q := by
  have hq_pos : 0 < q := by omega
  have huv_split : List.infSlice W i₁ p ++ List.infSlice W (i₁ + p) p = u ++ v := by
    rwa [Nat.two_mul, List.infSlice_add] at huv
  have hvu_split : List.infSlice W i₂ p ++ List.infSlice W (i₂ + p) p = v ++ u := by
    rwa [Nat.two_mul, List.infSlice_add] at hvu
  obtain ⟨hu₁, hv₁⟩ := List.append_inj huv_split (by rw [List.length_infSlice, hu_len])
  obtain ⟨hv₂, hu₂⟩ := List.append_inj hvu_split (by rw [List.length_infSlice, hv_len])
  have h_u : i₁ % q = (i₂ + p) % q := hsync_u i₁ (i₂ + p) hu₁ hu₂
  have h_v : (i₁ + p) % q = i₂ % q := hsync_v (i₁ + p) i₂ hv₁ hv₂
  have hsum_mod : (i₁ % q + (2 * p) % q) % q = i₁ % q := by
    rw [← Nat.add_mod, Nat.two_mul, ← Nat.add_assoc, Nat.add_mod (i₁ + p) p q, h_v,
      ← Nat.add_mod, ← h_u]
  have h2p : (2 * p) % q = 0 := eq_zero_of_add_mod_eq_left (Nat.mod_lt (2 * p) hq_pos) hsum_mod
  have hdvd : q ∣ p := dvd_of_odd_of_two_mul_mod_eq_zero hq_odd h2p
  refine ⟨hdvd, ?_⟩
  rw [← h_v, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero,
    Nat.mod_eq_of_lt (Nat.mod_lt i₁ hq_pos)]

/-! ### Uniform Block Injectivity and Slice Decomposition -/

/-- If a `q`-uniform block map `f : α → Fin q → β` (`0 < q`) has injective letter blocks
`a ↦ List.ofFn (f a)`, then `List.expandUniform f` is injective on finite words. -/
theorem expandUniform_injective {α β : Type*} {q : ℕ} (hq : 0 < q) {f : α → Fin q → β}
    (hf : Function.Injective (fun a ↦ List.ofFn (f a))) :
    Function.Injective (List.expandUniform f) := by
  intro u
  induction u with
  | nil =>
    intro v huv
    have hlen := congrArg List.length huv
    simp only [List.expandUniform_nil, List.length_nil, List.length_expandUniform] at hlen
    have hv0 : v.length = 0 := by
      rcases eq_or_ne v.length 0 with hv0 | hvne
      · exact hv0
      · have hpos : 0 < q * v.length := Nat.mul_pos hq (Nat.pos_of_ne_zero hvne)
        omega
    exact (List.eq_nil_of_length_eq_zero hv0).symm
  | cons a u' ih =>
    intro v huv
    cases v with
    | nil =>
      have hlen := congrArg List.length huv
      simp only [List.expandUniform_cons, List.expandUniform_nil, List.length_append,
        List.length_ofFn, List.length_expandUniform, List.length_nil] at hlen
      omega
    | cons b v' =>
      simp only [List.expandUniform_cons] at huv
      obtain ⟨hab, huv'⟩ := List.append_inj huv (by simp)
      rw [hf hab, ih huv']

/-- Canonical decomposition of a length-`(q * m)` slice of `InfiniteWord.applyUniform hq f w`
starting at block offset `q * a + r` (`1 ≤ m`, `r < q`) into a suffix of `f (w a)`, the full
uniform expansion of `List.infSlice w (a + 1) (m - 1)`, and a prefix of `f (w (a + m))`. -/
theorem infSlice_applyUniform_decomp {α β : Type*} {q : ℕ} (hq : 0 < q) (f : α → Fin q → β)
    (w : ℕ → α) (a m : ℕ) (hm : 1 ≤ m) {r : ℕ} (hr : r < q) :
    List.infSlice (InfiniteWord.applyUniform hq f w) (q * a + r) (q * m) =
      (List.ofFn (f (w a))).drop r ++
        List.expandUniform f (List.infSlice w (a + 1) (m - 1)) ++
        (List.ofFn (f (w (a + m)))).take r := by
  let A := List.ofFn (f (w a))
  let M := List.expandUniform f (List.infSlice w (a + 1) (m - 1))
  let B := List.ofFn (f (w (a + m)))
  have hw_split :
      List.infSlice w a (m + 1) = [w a] ++ List.infSlice w (a + 1) (m - 1) ++ [w (a + m)] := by
    rw [show m + 1 = (1 + (m - 1)) + 1 by omega, List.infSlice_add, List.infSlice_add,
      List.infSlice_one, List.infSlice_one, show a + (1 + (m - 1)) = a + m by omega]
  have hbig :
      List.infSlice (InfiniteWord.applyUniform hq f w) (q * a) (q * (m + 1)) = A ++ M ++ B := by
    dsimp [A, M, B]
    rw [InfiniteWord.infSlice_applyUniform_mul, hw_split, List.expandUniform_append,
      List.expandUniform_append, List.expandUniform_singleton, List.expandUniform_singleton]
  have hlhs :
      List.infSlice (InfiniteWord.applyUniform hq f w) (q * a + r) (q * m) =
        ((List.infSlice (InfiniteWord.applyUniform hq f w) (q * a) (q * (m + 1))).drop r).take
          (q * m) := by
    rw [List.infSlice_drop, List.infSlice_take, Nat.mul_add, Nat.mul_one,
      Nat.min_eq_left (by omega)]
  have hAtake_len : (A.take r).length = r := by rw [List.length_take, List.length_ofFn]; omega
  have hAdrop_len : (A.drop r).length = q - r := by rw [List.length_drop, List.length_ofFn]
  have hBtake_len : (B.take r).length = r := by rw [List.length_take, List.length_ofFn]; omega
  have hdrop : (A ++ M ++ B).drop r = A.drop r ++ M ++ B := by
    conv_lhs => rw [← List.take_append_drop r A]
    rw [List.append_assoc (A.take r) (A.drop r) M,
      List.append_assoc (A.take r) (A.drop r ++ M) B, List.drop_left' hAtake_len]
  have hlen_qm : (A.drop r ++ M ++ B.take r).length = q * m := by
    rw [List.length_append, List.length_append, hAdrop_len,
      show M.length = q * (m - 1) by simp [M], hBtake_len]
    have hqm : q * m = q * (m - 1) + q := by
      conv_lhs => rw [← Nat.sub_add_cancel hm]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have htake : (A.drop r ++ M ++ B).take (q * m) = A.drop r ++ M ++ B.take r := by
    conv_lhs => rw [← List.take_append_drop r B]
    rw [← List.append_assoc (A.drop r ++ M) (B.take r) (B.drop r), List.take_left' hlen_qm]
  rw [hlhs, hbig, hdrop, htake]

/-! ### Block-Aligned Equality Extraction and Half-Flip Descent -/

private lemma eq_of_infSlice_applyUniform_eq {α β : Type*} {q : ℕ} (hq : 0 < q)
    {f : α → Fin q → β} (hf_inj : Function.Injective (fun a ↦ List.ofFn (f a)))
    {w : ℕ → α} {b₁ b₂ m r : ℕ} (hm : 1 ≤ m) (hr : r < q)
    (heq : List.infSlice (InfiniteWord.applyUniform hq f w) (q * b₁ + r) (q * m) =
      List.infSlice (InfiniteWord.applyUniform hq f w) (q * b₂ + r) (q * m)) :
    (List.ofFn (f (w b₁))).drop r = (List.ofFn (f (w b₂))).drop r ∧
      List.infSlice w (b₁ + 1) (m - 1) = List.infSlice w (b₂ + 1) (m - 1) ∧
      (List.ofFn (f (w (b₁ + m)))).take r = (List.ofFn (f (w (b₂ + m)))).take r := by
  rw [infSlice_applyUniform_decomp hq f w b₁ m hm hr,
    infSlice_applyUniform_decomp hq f w b₂ m hm hr] at heq
  obtain ⟨hleft, htake⟩ := List.append_inj heq (by simp)
  obtain ⟨hdrop, hmid_exp⟩ := List.append_inj hleft (by simp)
  exact ⟨hdrop, expandUniform_injective hq hf_inj hmid_exp, htake⟩

private lemma split_halfFlip_slices_applyUniform {α β : Type*} {q m : ℕ} (hq : 0 < q)
    {f : α → Fin q → β} {w : ℕ → α} {u v : List β}
    (hu_len : u.length = q * m) (hv_len : v.length = q * m) {a₁ a₂ r : ℕ}
    (huv : List.infSlice (InfiniteWord.applyUniform hq f w) (q * a₁ + r) (2 * (q * m)) = u ++ v)
    (hvu : List.infSlice (InfiniteWord.applyUniform hq f w) (q * a₂ + r) (2 * (q * m)) = v ++ u) :
    List.infSlice (InfiniteWord.applyUniform hq f w) (q * a₁ + r) (q * m) =
        List.infSlice (InfiniteWord.applyUniform hq f w) (q * (a₂ + m) + r) (q * m) ∧
      List.infSlice (InfiniteWord.applyUniform hq f w) (q * (a₁ + m) + r) (q * m) =
        List.infSlice (InfiniteWord.applyUniform hq f w) (q * a₂ + r) (q * m) := by
  have hidx₁ : (q * a₁ + r) + q * m = q * (a₁ + m) + r := by rw [Nat.mul_add]; omega
  have hidx₂ : (q * a₂ + r) + q * m = q * (a₂ + m) + r := by rw [Nat.mul_add]; omega
  have huv_split :
      List.infSlice (InfiniteWord.applyUniform hq f w) (q * a₁ + r) (q * m) ++
        List.infSlice (InfiniteWord.applyUniform hq f w) (q * (a₁ + m) + r) (q * m) = u ++ v := by
    rwa [Nat.two_mul, List.infSlice_add, hidx₁] at huv
  have hvu_split :
      List.infSlice (InfiniteWord.applyUniform hq f w) (q * a₂ + r) (q * m) ++
        List.infSlice (InfiniteWord.applyUniform hq f w) (q * (a₂ + m) + r) (q * m) = v ++ u := by
    rwa [Nat.two_mul, List.infSlice_add, hidx₂] at hvu
  obtain ⟨hu₁, hv₁⟩ := List.append_inj huv_split (by rw [List.length_infSlice, hu_len])
  obtain ⟨hv₂, hu₂⟩ := List.append_inj hvu_split (by rw [List.length_infSlice, hv_len])
  exact ⟨hu₁.trans hu₂.symm, hv₁.trans hv₂.symm⟩

private lemma infSlice_append_last_eq {α : Type*} (w : ℕ → α) (k m : ℕ) (hm : 1 ≤ m) :
    List.infSlice w (k + 1) (m - 1) ++ [w (k + m)] = List.infSlice w (k + 1) m := by
  conv_rhs => rw [show m = (m - 1) + 1 by omega, List.infSlice_succ,
    show (k + 1) + (m - 1) = k + m by omega]

private lemma cons_infSlice_eq {α : Type*} (w : ℕ → α) (k m : ℕ) (hm : 1 ≤ m) :
    w k :: List.infSlice w (k + 1) (m - 1) = List.infSlice w k m := by
  conv_rhs => rw [show m = 1 + (m - 1) by omega, List.infSlice_add, List.infSlice_one,
    List.singleton_append]

/-- Prefix / right-extension half-flip descent: when the block offset `r < q` satisfies
`α_len ≤ r` and length-`α_len` block prefixes uniquely determine right extensions of nonempty
factors in `w`, a period-`(q * m)` half-flip (`2 ≤ m`) at offset `r` in
`InfiniteWord.applyUniform hq f w` descends to a period-`m` half-flip in `w`. -/
theorem hasHalfFlipOfPeriod_of_applyUniform_prefix {α β : Type*} {q m α_len : ℕ}
    (hq : 0 < q) (hm : 2 ≤ m) {f : α → Fin q → β}
    (hf_inj : Function.Injective (fun a ↦ List.ofFn (f a)))
    {w : ℕ → α}
    (hpref_uniq : ∀ (U : List α), U ≠ [] → ∀ a b : α,
      List.IsFactorOfInf (U ++ [a]) w → List.IsFactorOfInf (U ++ [b]) w →
      (List.ofFn (f a)).take α_len = (List.ofFn (f b)).take α_len → a = b)
    {u v : List β} (hu_len : u.length = q * m) (hv_len : v.length = q * m)
    {a₁ a₂ r : ℕ} (hr_lt : r < q) (hr_ge : α_len ≤ r)
    (huv : List.infSlice (InfiniteWord.applyUniform hq f w) (q * a₁ + r) (2 * (q * m)) = u ++ v)
    (hvu : List.infSlice (InfiniteWord.applyUniform hq f w) (q * a₂ + r) (2 * (q * m)) = v ++ u) :
    InfiniteWord.HasHalfFlipOfPeriod m w := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hu_slice, hv_slice⟩ := split_halfFlip_slices_applyUniform hq hu_len hv_len huv hvu
  obtain ⟨_, hu_mid, hu_take⟩ := eq_of_infSlice_applyUniform_eq hq hf_inj hm1 hr_lt hu_slice
  obtain ⟨_, hv_mid, hv_take⟩ := eq_of_infSlice_applyUniform_eq hq hf_inj hm1 hr_lt hv_slice
  let U := List.infSlice w (a₁ + 1) (m - 1)
  let V := List.infSlice w (a₁ + m + 1) (m - 1)
  have hU_ne : U ≠ [] := by rw [List.ne_nil_iff_length_pos, List.length_infSlice]; omega
  have hV_ne : V ≠ [] := by rw [List.ne_nil_iff_length_pos, List.length_infSlice]; omega
  have hU_fac₁ : List.IsFactorOfInf (U ++ [w (a₁ + m)]) w := by
    dsimp [U]; rw [infSlice_append_last_eq w a₁ m hm1]; exact List.isFactorOfInf_infSlice w _ m
  have hU_fac₂ : List.IsFactorOfInf (U ++ [w (a₂ + m + m)]) w := by
    dsimp [U]; rw [hu_mid, infSlice_append_last_eq w (a₂ + m) m hm1]
    exact List.isFactorOfInf_infSlice w _ m
  have hU_pref :
      (List.ofFn (f (w (a₁ + m)))).take α_len = (List.ofFn (f (w (a₂ + m + m)))).take α_len := by
    have h := congrArg (List.take α_len) hu_take
    rwa [List.take_take, List.take_take, Nat.min_eq_left hr_ge] at h
  have hw_u : w (a₁ + m) = w (a₂ + m + m) :=
    hpref_uniq U hU_ne (w (a₁ + m)) (w (a₂ + m + m)) hU_fac₁ hU_fac₂ hU_pref
  have hV_fac₁ : List.IsFactorOfInf (V ++ [w (a₁ + m + m)]) w := by
    dsimp [V]; rw [infSlice_append_last_eq w (a₁ + m) m hm1]
    exact List.isFactorOfInf_infSlice w _ m
  have hV_fac₂ : List.IsFactorOfInf (V ++ [w (a₂ + m)]) w := by
    dsimp [V]; rw [hv_mid, infSlice_append_last_eq w a₂ m hm1]
    exact List.isFactorOfInf_infSlice w _ m
  have hV_pref :
      (List.ofFn (f (w (a₁ + m + m)))).take α_len = (List.ofFn (f (w (a₂ + m)))).take α_len := by
    have h := congrArg (List.take α_len) hv_take
    rwa [List.take_take, List.take_take, Nat.min_eq_left hr_ge] at h
  have hw_v : w (a₁ + m + m) = w (a₂ + m) :=
    hpref_uniq V hV_ne (w (a₁ + m + m)) (w (a₂ + m)) hV_fac₁ hV_fac₂ hV_pref
  let U' := U ++ [w (a₁ + m)]
  let V' := V ++ [w (a₁ + m + m)]
  have hU'_eq₁ : U' = List.infSlice w (a₁ + 1) m := infSlice_append_last_eq w a₁ m hm1
  have hV'_eq₁ : V' = List.infSlice w (a₁ + m + 1) m := infSlice_append_last_eq w (a₁ + m) m hm1
  have hU'_eq₂ : U' = List.infSlice w (a₂ + m + 1) m := by
    dsimp [U', U]; rw [hu_mid, hw_u]; exact infSlice_append_last_eq w (a₂ + m) m hm1
  have hV'_eq₂ : V' = List.infSlice w (a₂ + 1) m := by
    dsimp [V', V]; rw [hv_mid, hw_v]; exact infSlice_append_last_eq w a₂ m hm1
  rw [InfiniteWord.hasHalfFlipOfPeriod_iff]
  refine ⟨hm1, U', V', ?_, ?_, ?_, ?_⟩
  · rw [hU'_eq₁, List.length_infSlice]
  · rw [hV'_eq₁, List.length_infSlice]
  · rw [hU'_eq₁, hV'_eq₁, show a₁ + m + 1 = (a₁ + 1) + m by omega, ← List.infSlice_add]
    exact List.isFactorOfInf_infSlice w (a₁ + 1) (m + m)
  · rw [hV'_eq₂, hU'_eq₂, show a₂ + m + 1 = (a₂ + 1) + m by omega, ← List.infSlice_add]
    exact List.isFactorOfInf_infSlice w (a₂ + 1) (m + m)

/-- Suffix / left-extension half-flip descent: when the block offset `r < q` satisfies
`β_len ≤ q - r` and length-`β_len` block suffixes uniquely determine left extensions of nonempty
factors in `w`, a period-`(q * m)` half-flip (`2 ≤ m`) at offset `r` in
`InfiniteWord.applyUniform hq f w` descends to a period-`m` half-flip in `w`. -/
theorem hasHalfFlipOfPeriod_of_applyUniform_suffix {α β : Type*} {q m β_len : ℕ}
    (hq : 0 < q) (hm : 2 ≤ m) {f : α → Fin q → β}
    (hf_inj : Function.Injective (fun a ↦ List.ofFn (f a)))
    {w : ℕ → α}
    (hsuff_uniq : ∀ (U : List α), U ≠ [] → ∀ a b : α,
      List.IsFactorOfInf (a :: U) w → List.IsFactorOfInf (b :: U) w →
      (List.ofFn (f a)).drop (q - β_len) = (List.ofFn (f b)).drop (q - β_len) → a = b)
    {u v : List β} (hu_len : u.length = q * m) (hv_len : v.length = q * m)
    {a₁ a₂ r : ℕ} (hr_lt : r < q) (hr_suff : β_len ≤ q - r)
    (huv : List.infSlice (InfiniteWord.applyUniform hq f w) (q * a₁ + r) (2 * (q * m)) = u ++ v)
    (hvu : List.infSlice (InfiniteWord.applyUniform hq f w) (q * a₂ + r) (2 * (q * m)) = v ++ u) :
    InfiniteWord.HasHalfFlipOfPeriod m w := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hu_slice, hv_slice⟩ := split_halfFlip_slices_applyUniform hq hu_len hv_len huv hvu
  obtain ⟨hu_drop, hu_mid, _⟩ := eq_of_infSlice_applyUniform_eq hq hf_inj hm1 hr_lt hu_slice
  obtain ⟨hv_drop, hv_mid, _⟩ := eq_of_infSlice_applyUniform_eq hq hf_inj hm1 hr_lt hv_slice
  let U := List.infSlice w (a₁ + 1) (m - 1)
  let V := List.infSlice w (a₁ + m + 1) (m - 1)
  have hU_ne : U ≠ [] := by rw [List.ne_nil_iff_length_pos, List.length_infSlice]; omega
  have hV_ne : V ≠ [] := by rw [List.ne_nil_iff_length_pos, List.length_infSlice]; omega
  have hU_fac₁ : List.IsFactorOfInf (w a₁ :: U) w := by
    dsimp [U]; rw [cons_infSlice_eq w a₁ m hm1]; exact List.isFactorOfInf_infSlice w a₁ m
  have hU_fac₂ : List.IsFactorOfInf (w (a₂ + m) :: U) w := by
    dsimp [U]; rw [hu_mid, cons_infSlice_eq w (a₂ + m) m hm1]
    exact List.isFactorOfInf_infSlice w (a₂ + m) m
  have hU_suff :
      (List.ofFn (f (w a₁))).drop (q - β_len) =
        (List.ofFn (f (w (a₂ + m)))).drop (q - β_len) := by
    have h := congrArg (List.drop (q - β_len - r)) hu_drop
    rw [List.drop_drop, List.drop_drop] at h
    simpa [show r + (q - β_len - r) = q - β_len by omega,
      show q - β_len - r + r = q - β_len by omega] using h
  have hw_u : w a₁ = w (a₂ + m) :=
    hsuff_uniq U hU_ne (w a₁) (w (a₂ + m)) hU_fac₁ hU_fac₂ hU_suff
  have hV_fac₁ : List.IsFactorOfInf (w (a₁ + m) :: V) w := by
    dsimp [V]; rw [cons_infSlice_eq w (a₁ + m) m hm1]; exact List.isFactorOfInf_infSlice w _ m
  have hV_fac₂ : List.IsFactorOfInf (w a₂ :: V) w := by
    dsimp [V]; rw [hv_mid, cons_infSlice_eq w a₂ m hm1]; exact List.isFactorOfInf_infSlice w a₂ m
  have hV_suff :
      (List.ofFn (f (w (a₁ + m)))).drop (q - β_len) =
        (List.ofFn (f (w a₂))).drop (q - β_len) := by
    have h := congrArg (List.drop (q - β_len - r)) hv_drop
    rw [List.drop_drop, List.drop_drop] at h
    simpa [show r + (q - β_len - r) = q - β_len by omega,
      show q - β_len - r + r = q - β_len by omega] using h
  have hw_v : w (a₁ + m) = w a₂ :=
    hsuff_uniq V hV_ne (w (a₁ + m)) (w a₂) hV_fac₁ hV_fac₂ hV_suff
  let U' := w a₁ :: U
  let V' := w (a₁ + m) :: V
  have hU'_eq₁ : U' = List.infSlice w a₁ m := cons_infSlice_eq w a₁ m hm1
  have hV'_eq₁ : V' = List.infSlice w (a₁ + m) m := cons_infSlice_eq w (a₁ + m) m hm1
  have hU'_eq₂ : U' = List.infSlice w (a₂ + m) m := by
    dsimp [U', U]; rw [hu_mid, hw_u]; exact cons_infSlice_eq w (a₂ + m) m hm1
  have hV'_eq₂ : V' = List.infSlice w a₂ m := by
    dsimp [V', V]; rw [hv_mid, hw_v]; exact cons_infSlice_eq w a₂ m hm1
  rw [InfiniteWord.hasHalfFlipOfPeriod_iff]
  refine ⟨hm1, U', V', ?_, ?_, ?_, ?_⟩
  · rw [hU'_eq₁, List.length_infSlice]
  · rw [hV'_eq₁, List.length_infSlice]
  · rw [hU'_eq₁, hV'_eq₁, ← List.infSlice_add]
    exact List.isFactorOfInf_infSlice w a₁ (m + m)
  · rw [hV'_eq₂, hU'_eq₂, ← List.infSlice_add]
    exact List.isFactorOfInf_infSlice w a₂ (m + m)

/-- Combined odd-`q` uniform-block half-flip descent under the tight threshold bound
`α_len + β_len ≤ q + 1`: if `2 * q ≤ p`, length-`p` factors of `applyUniform _ f w` synchronize
modulo `q`, and both length-`α_len` prefixes (for right extensions) and length-`β_len` suffixes
(for left extensions) uniquely determine factor extensions in `w`, then any half-flip of period
`p` in `applyUniform _ f w` satisfies `q ∣ p` and descends to a half-flip of period `p / q` in
`w`. -/
theorem hasHalfFlipOfPeriod_of_applyUniform {α β : Type*} {q p α_len β_len : ℕ}
    (hq_odd : q % 2 = 1) (hp_ge : 2 * q ≤ p) (hαβ : α_len + β_len ≤ q + 1)
    {f : α → Fin q → β}
    (hf_inj : Function.Injective (fun a ↦ List.ofFn (f a)))
    {w : ℕ → α}
    (hpref_uniq : ∀ (U : List α), U ≠ [] → ∀ a b : α,
      List.IsFactorOfInf (U ++ [a]) w → List.IsFactorOfInf (U ++ [b]) w →
      (List.ofFn (f a)).take α_len = (List.ofFn (f b)).take α_len → a = b)
    (hsuff_uniq : ∀ (U : List α), U ≠ [] → ∀ a b : α,
      List.IsFactorOfInf (a :: U) w → List.IsFactorOfInf (b :: U) w →
      (List.ofFn (f a)).drop (q - β_len) = (List.ofFn (f b)).drop (q - β_len) → a = b)
    (hsync : ∀ {t : List β}, t.length = p → ∀ i j : ℕ,
      List.infSlice (InfiniteWord.applyUniform (by omega : 0 < q) f w) i p = t →
      List.infSlice (InfiniteWord.applyUniform (by omega : 0 < q) f w) j p = t →
      i % q = j % q)
    (hhf : InfiniteWord.HasHalfFlipOfPeriod p
      (InfiniteWord.applyUniform (by omega : 0 < q) f w)) :
    q ∣ p ∧ InfiniteWord.HasHalfFlipOfPeriod (p / q) w := by
  have hq : 0 < q := by omega
  rcases InfiniteWord.hasHalfFlipOfPeriod_iff.mp hhf with ⟨_, u, v, hu_len, hv_len, huv_f, hvu_f⟩
  rcases List.isFactorOfInf_iff.mp huv_f with ⟨i₁, hi₁⟩
  rcases List.isFactorOfInf_iff.mp hvu_f with ⟨i₂, hi₂⟩
  rw [List.length_append, hu_len, hv_len, ← Nat.two_mul] at hi₁
  rw [List.length_append, hv_len, hu_len, ← Nat.two_mul] at hi₂
  obtain ⟨hdvd, hmod⟩ :=
    dvd_period_and_mod_eq_of_sync hq_odd hu_len hv_len hi₁ hi₂
      (fun x y hx hy ↦ hsync hu_len x y hx hy) (fun x y hx hy ↦ hsync hv_len x y hx hy)
  refine ⟨hdvd, ?_⟩
  let m := p / q
  have hp_eq : q * m = p := Nat.mul_div_cancel' hdvd
  have hm : 2 ≤ m := by
    by_contra hlt
    have hmul : q * m ≤ q * 1 := Nat.mul_le_mul_left q (by omega)
    omega
  let r := i₁ % q
  have hr_lt : r < q := Nat.mod_lt i₁ hq
  have hi₁_eq : q * (i₁ / q) + r = i₁ := Nat.div_add_mod i₁ q
  have hi₂_eq : q * (i₂ / q) + r = i₂ := by dsimp [r]; rw [hmod]; exact Nat.div_add_mod i₂ q
  have hu_len' : u.length = q * m := hu_len.trans hp_eq.symm
  have hv_len' : v.length = q * m := hv_len.trans hp_eq.symm
  have huv' :
      List.infSlice (InfiniteWord.applyUniform hq f w) (q * (i₁ / q) + r) (2 * (q * m)) =
        u ++ v := by rwa [hi₁_eq, hp_eq]
  have hvu' :
      List.infSlice (InfiniteWord.applyUniform hq f w) (q * (i₂ / q) + r) (2 * (q * m)) =
        v ++ u := by rwa [hi₂_eq, hp_eq]
  rcases le_or_gt α_len r with hr_ge | hr_gt
  · exact hasHalfFlipOfPeriod_of_applyUniform_prefix hq hm hf_inj hpref_uniq
      hu_len' hv_len' hr_lt hr_ge huv' hvu'
  · exact hasHalfFlipOfPeriod_of_applyUniform_suffix hq hm hf_inj hsuff_uniq
      hu_len' hv_len' hr_lt (by omega) huv' hvu'

end Papers.arxiv_2605_18811

end
