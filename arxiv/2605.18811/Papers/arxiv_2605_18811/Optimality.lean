module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Ochem, "Half-flips are 5-avoidable",
   arXiv:2605.18811, https://arxiv.org/abs/2605.18811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.HalfFlip

import Mathlib.Logic.Equiv.Basic

/-!
# Backtracking Optimality of $k$-Half-Flip Avoidability Bounds (`arXiv:2605.18811`)

This module formalizes the backtracking sharpness results in Section 1 (`main.tex:66`) of Pascal
Ochem, *Half-flips are 5-avoidable* (`arXiv:2605.18811`), proving under standard Lean axioms that
the avoidability thresholds $(1, 5)$, $(2, 3)$, and $(4, 2)$ are best possible in both alphabet
size $q$ and minimum avoided period $k$:

- **Alphabet-size & period optimality**: $1$-half-flips are unavoidable for $q \le 4$,
  $2$-half-flips for $q \le 2$, $k$-half-flips ($k \ge 1$) for $q \le 1$, and $k$-half-flips
  ($k \le 3$) for $q = 2$.
-/

public section

namespace Papers.arxiv_2605_18811

/-! ### Kernel backtracking certificate verifier and soundness -/

private def mkU (n : ℕ) : List Unit := Nat.rec [] (fun _ acc ↦ () :: acc) n
private lemma length_mkU (n : ℕ) : (mkU n).length = n := by
  induction n with | zero => rfl | succ _ ih => exact congrArg Nat.succ ih

private def dropU : List Unit → List ℕ → List ℕ
  | [], w => w | _ :: _, [] => [] | _ :: us, _ :: xs => dropU us xs
private lemma dropU_eq_drop (us : List Unit) (w : List ℕ) : dropU us w = w.drop us.length := by
  induction us generalizing w with | nil => rfl | cons _ _ ih => cases w <;> simp [dropU, ih]

private def eqPrefixU : List Unit → List ℕ → List ℕ → Bool
  | [], _, _ => true
  | _ :: _, [], _ | _ :: _, _, [] => false
  | _ :: us, x :: xs, y :: ys => Nat.beq x y && eqPrefixU us xs ys
private lemma eqPrefixU_sound :
    ∀ {us : List Unit} {xs ys : List ℕ}, eqPrefixU us xs ys = true →
      us.length ≤ xs.length ∧ us.length ≤ ys.length ∧ xs.take us.length = ys.take us.length
  | [], _, _, _ => ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
  | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [eqPrefixU] at h
  | _ :: us, _ :: _, _ :: _, h => by
    simp only [eqPrefixU, Bool.and_eq_true, Nat.beq_eq] at h
    rcases eqPrefixU_sound h.2 with ⟨hx, hy, htake⟩
    exact ⟨Nat.succ_le_succ hx, Nat.succ_le_succ hy, by simp [h.1, htake]⟩

private def hasRunPrefixU (c : ℕ) : List Unit → List ℕ → Bool
  | [], _ => true | _ :: _, [] => false
  | _ :: us, x :: xs => Nat.beq x c && hasRunPrefixU c us xs
private lemma hasRunPrefixU_sound {c : ℕ} :
    ∀ {us : List Unit} {w : List ℕ},
      hasRunPrefixU c us w = true → List.replicate us.length c <+: w
  | [], _, _ => List.nil_prefix
  | _ :: _, [], h => by simp [hasRunPrefixU] at h
  | _ :: _, _ :: _, h => by
    simp only [hasRunPrefixU, Bool.and_eq_true, Nat.beq_eq] at h
    rcases hasRunPrefixU_sound h.2 with ⟨t, rfl⟩
    exact h.1 ▸ ⟨t, rfl⟩

private def checkHalfFlipAt (p i : ℕ) (w : List ℕ) : Bool :=
  Nat.ble 1 p &&
    let pu := mkU p; let yi := dropU (mkU i) w
    eqPrefixU pu (dropU pu w) yi && eqPrefixU pu w (dropU pu yi)
private lemma checkHalfFlipAt_sound {p i : ℕ} {w : List ℕ}
    (h : checkHalfFlipAt p i w = true) : List.HasHalfFlipOfPeriod p w := by
  simp only [checkHalfFlipAt, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨hp1, h1, h2⟩
  rcases eqPrefixU_sound h1 with ⟨hvp_len, _, hv_eq⟩
  rcases eqPrefixU_sound h2 with ⟨hw_len, _, hu_eq⟩
  simp only [dropU_eq_drop, length_mkU] at hvp_len hv_eq hw_len hu_eq
  let u := w.take p; let v := (w.drop p).take p
  have huv : u ++ v <:+: w := ⟨[], (w.drop p).drop p, by
    simp only [List.nil_append, u, v, List.append_assoc, List.take_append_drop]⟩
  have hvu : v ++ u <:+: w := ⟨w.take i, ((w.drop i).drop p).drop p, by
    simp only [u, v, hv_eq, hu_eq, List.append_assoc, List.take_append_drop]⟩
  exact List.hasHalfFlipOfPeriod_iff.mpr ⟨hp1, u, v,
    by rw [List.length_take, Nat.min_eq_left hw_len],
    by rw [List.length_take, Nat.min_eq_left hvp_len], huv, hvu⟩

private def verifyChild (k : ℕ) (ru : List Unit) (w : List ℕ)
    (recNode : List ℕ → List ℕ → Bool × List ℕ) (c : ℕ) : List ℕ → Bool × List ℕ
  | [] => (false, [])
  | tok :: ts =>
    let w' := c :: w
    cond (Nat.beq tok 0) (recNode w' ts)
      (cond (Nat.beq tok 1) ((match ru with | [] => false | _ :: _ => hasRunPrefixU c ru w'), ts)
        (let code := Nat.sub tok 2; let p := Nat.succ (Nat.div code 64)
         (Nat.ble k p && checkHalfFlipAt p (Nat.mod code 64) w', ts)))
private lemma verifyChild_spec {k : ℕ} {ru : List Unit} {w : List ℕ}
    {recNode : List ℕ → List ℕ → Bool × List ℕ} {c : ℕ} {ts : List ℕ}
    (h : (verifyChild k ru w recNode c ts).1 = true) :
    (1 ≤ ru.length ∧ hasRunPrefixU c ru (c :: w) = true) ∨
      List.ContainsHalfFlip k (c :: w) ∨ ∃ ts' : List ℕ, (recNode (c :: w) ts').1 = true := by
  cases ts with
  | nil => simp [verifyChild] at h
  | cons tok ts' =>
    simp only [verifyChild] at h
    cases h0 : Nat.beq tok 0
    · rw [h0] at h; cases h1 : Nat.beq tok 1
      · rw [h1] at h; simp only [Bool.cond_false, Bool.and_eq_true, Nat.ble_eq] at h
        exact Or.inr (Or.inl ((checkHalfFlipAt_sound h.2).containsHalfFlip h.1))
      · rw [h1] at h; simp only [Bool.cond_false, Bool.cond_true] at h
        cases ru with | nil => simp at h | cons _ _ => exact Or.inl ⟨by simp, h⟩
    · rw [h0, Bool.cond_true] at h; exact Or.inr (Or.inr ⟨ts', h⟩)

private def verifyChildren (k : ℕ) (ru : List Unit) (w : List ℕ)
    (recNode : List ℕ → List ℕ → Bool × List ℕ) : List ℕ → List ℕ → Bool × List ℕ
  | [], ts => (true, ts)
  | c :: cs, ts =>
    match verifyChild k ru w recNode c ts with
    | (true, ts') => verifyChildren k ru w recNode cs ts' | (false, ts') => (false, ts')
private lemma verifyChildren_spec {k : ℕ} {ru : List Unit} {w : List ℕ}
    {recNode : List ℕ → List ℕ → Bool × List ℕ} :
    ∀ {alph ts : List ℕ}, (verifyChildren k ru w recNode alph ts).1 = true →
      ∀ {c : ℕ}, c ∈ alph → ∃ ts_c : List ℕ, (verifyChild k ru w recNode c ts_c).1 = true
  | [], _, _, _, hc => by cases hc
  | a :: cs, ts, h, c, hc => by
    simp only [verifyChildren] at h
    cases h1 : verifyChild k ru w recNode a ts with | mk b ts' =>
      rw [h1] at h
      cases b with
      | false => simp at h
      | true =>
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact ⟨ts, by simp [h1]⟩
        · exact verifyChildren_spec h hmem

private def verifyNodeU (k : ℕ) (alph : List ℕ) (ru : List Unit) :
    List Unit → List ℕ → List ℕ → Bool × List ℕ
  | [], _, ts => (false, ts)
  | _ :: fuel, w, ts => verifyChildren k ru w (verifyNodeU k alph ru fuel) alph ts

private inductive HTree where
  | leaf : ℕ → HTree | fork : HTree → HTree → HTree
private def decodeBits (root : HTree) : List Unit → HTree → ℕ → List ℕ → List ℕ
  | [], _, _, acc => acc
  | _ :: us, node, x, acc =>
    match node with
    | .leaf tok => tok :: decodeBits root us root x acc
    | .fork l r =>
      cond (Nat.ble x 1) acc
        (decodeBits root us (cond (Nat.beq (Nat.mod x 2) 0) l r) (Nat.div x 2) acc)
private def unpackCert (root : HTree) (uFuel : List Unit) : List ℕ → List ℕ
  | [] => [] | x :: xs => decodeBits root uFuel root x (unpackCert root uFuel xs)

private lemma verifyNodeU_sound {k : ℕ} {ru : List Unit} {alph : List ℕ} {V : ℕ → ℕ}
    (halph : ∀ n, V n ∈ alph) (hAvoid : InfiniteWord.AvoidsHalfFlips k V)
    (hNoRun : 1 ≤ ru.length → ∀ c ∈ alph, ¬ List.IsFactorOfInf (List.replicate ru.length c) V) :
    ∀ (fuel : List Unit) (w ts : List ℕ),
      (verifyNodeU k alph ru fuel w ts).1 = true → ∀ (m : ℕ), (List.infPrefix V m).reverse ≠ w
  | [], _, _, h, _, _ => by simp [verifyNodeU] at h
  | _ :: fuel, w, ts, h, m, hmw => by
    simp only [verifyNodeU] at h
    have hstep : (List.infPrefix V (m + 1)).reverse = V m :: w := by
      rw [List.infPrefix_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, hmw]
    rcases verifyChildren_spec h (halph m) with ⟨ts_c, hchild⟩
    rcases verifyChild_spec hchild with ⟨hfr, hrun⟩ | hhf | ⟨ts', hrec⟩
    · rcases hstep ▸ hasRunPrefixU_sound hrun with ⟨t, ht⟩
      have hrev := congrArg List.reverse ht
      rw [List.reverse_append, List.reverse_replicate, List.reverse_reverse] at hrev
      exact hNoRun hfr (V m) (halph m) (List.IsFactorOfInf.of_infix
        ⟨t.reverse, [], by simp [hrev]⟩ (List.isFactorOfInf_infPrefix V (m + 1)))
    · rw [List.containsHalfFlip_iff_exists_period] at hhf
      rcases hhf with ⟨p, hkp, hp⟩
      have hrev_hf : List.ContainsHalfFlip k (List.infPrefix V (m + 1)) := by
        have h1 := hp.reverse.containsHalfFlip hkp
        rwa [← hstep, List.reverse_reverse] at h1
      exact List.avoidsHalfFlips_iff.mp
        (InfiniteWord.avoidsHalfFlips_iff_forall_infPrefix.mp hAvoid (m + 1)) hrev_hf
    · exact verifyNodeU_sound halph hAvoid hNoRun fuel (V m :: w) ts' hrec (m + 1) hstep

/-! ### Symmetry, shift invariance, and run-length normalization -/

private def shiftWord {α : Type*} (W : ℕ → α) (s : ℕ) : ℕ → α := fun n ↦ W (s + n)
private lemma infSlice_shiftWord {α : Type*} (W : ℕ → α) (s i n : ℕ) :
    List.infSlice (shiftWord W s) i n = List.infSlice W (s + i) n := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  simp [List.getElem_infSlice, shiftWord, Nat.add_assoc]
private lemma isFactorOfInf_of_shiftWord {α : Type*} {u : List α} {W : ℕ → α} {s : ℕ}
    (h : List.IsFactorOfInf u (shiftWord W s)) : List.IsFactorOfInf u W := by
  rw [List.isFactorOfInf_iff] at h ⊢; rcases h with ⟨i, hi⟩
  exact ⟨s + i, by rwa [infSlice_shiftWord] at hi⟩
private lemma avoidsHalfFlips_shiftWord {α : Type*} {k : ℕ} (s : ℕ) {W : ℕ → α}
    (h : InfiniteWord.AvoidsHalfFlips k W) : InfiniteWord.AvoidsHalfFlips k (shiftWord W s) := by
  rw [InfiniteWord.avoidsHalfFlips_iff, InfiniteWord.containsHalfFlip_iff] at h ⊢
  rintro ⟨u, v, hu, hlen, hk, huv, hvu⟩
  exact h ⟨u, v, hu, hlen, hk, isFactorOfInf_of_shiftWord huv, isFactorOfInf_of_shiftWord hvu⟩

private def HasMonoRun {q : ℕ} (r : ℕ) (W : ℕ → Fin q) : Prop :=
  ∃ c : Fin q, List.IsFactorOfInf (List.replicate r c) W
private lemma not_hasMonoRun_six_of_avoids_three {W : ℕ → Fin 2}
    (hW : InfiniteWord.AvoidsHalfFlips 3 W) : ¬ HasMonoRun 6 W := by
  rintro ⟨c, hfac⟩
  have hrep : List.replicate 6 c = List.replicate 3 c ++ List.replicate 3 c := by
    rw [← List.replicate_add]
  rw [hrep] at hfac
  exact InfiniteWord.avoidsHalfFlips_iff.mp hW (InfiniteWord.containsHalfFlip_iff.mpr
    ⟨List.replicate 3 c, List.replicate 3 c, by simp, rfl, by simp, hfac, hfac⟩)

private lemma no_run_transfer {R s : ℕ} {W : ℕ → Fin 2} (π : Fin 2 ≃ Fin 2)
    (hNoR : ¬ HasMonoRun R W) :
    ∀ d ∈ ([0, 1] : List ℕ),
      ¬ List.IsFactorOfInf (List.replicate R d) (Fin.val ∘ (π ∘ shiftWord W s)) := by
  intro d hd hfacV
  let b : Fin 2 := ⟨d, by simp at hd; omega⟩
  have hmap_val : (List.replicate R b).map Fin.val = List.replicate R d := by simp [b]
  rw [← hmap_val] at hfacV
  have hfacW' := (List.isFactorOfInf_map_comp_iff Fin.val_injective).mp hfacV
  let a : Fin 2 := π.symm b
  have hmap_pi : (List.replicate R a).map π = List.replicate R b := by simp [a]
  rw [← hmap_pi] at hfacW'
  have hfacShift := (List.isFactorOfInf_map_comp_iff π.injective).mp hfacW'
  exact hNoR ⟨a, isFactorOfInf_of_shiftWord hfacShift⟩
private lemma mem_binary_alph (x : Fin 2) : x.1 ∈ ([0, 1] : List ℕ) := by
  have h := x.isLt; simp; omega

private lemma normalize_preceded_run {r : ℕ} {W : ℕ → Fin 2}
    (hW : InfiniteWord.AvoidsHalfFlips 3 W) (hNoSucc : ¬ HasMonoRun (r + 1) W)
    (hHasShift : HasMonoRun r (shiftWord W 1)) :
    ∃ V : ℕ → ℕ, (∀ n, V n ∈ ([0, 1] : List ℕ)) ∧ InfiniteWord.AvoidsHalfFlips 3 V ∧
      (∀ c ∈ ([0, 1] : List ℕ), ¬ List.IsFactorOfInf (List.replicate (r + 1) c) V) ∧
      (List.infPrefix V (r + 1)).reverse = List.replicate r 0 ++ [1] := by
  rcases hHasShift with ⟨c, hfac⟩
  rw [List.isFactorOfInf_iff, List.length_replicate] at hfac
  rcases hfac with ⟨s, hs⟩; rw [infSlice_shiftWord, Nat.add_comm 1 s] at hs
  have hslice_succ : List.infSlice W s (1 + r) = W s :: List.replicate r c := by
    rw [List.infSlice_add, List.infSlice_one, hs, List.singleton_append]
  have hne : W s ≠ c := fun heq ↦ by
    have hrep : List.infSlice W s (1 + r) = List.replicate (r + 1) c := by
      rw [hslice_succ, heq, List.replicate_succ]
    rw [Nat.add_comm 1 r] at hrep
    exact hNoSucc ⟨c, hrep ▸ List.isFactorOfInf_infSlice W s (r + 1)⟩
  let π : Fin 2 ≃ Fin 2 := Equiv.swap c 0
  let W' : ℕ → Fin 2 := π ∘ shiftWord W s
  have hW' := (avoidsHalfFlips_shiftWord s hW).comp_injective π.injective
  let V : ℕ → ℕ := Fin.val ∘ W'
  refine ⟨V, fun n ↦ mem_binary_alph (W' n), hW'.comp_injective Fin.val_injective,
    no_run_transfer π hNoSucc, ?_⟩
  have hpi_ne : π (W s) ≠ 0 :=
    fun h0 ↦ hne (π.injective (h0.trans (Equiv.swap_apply_left c 0).symm))
  have hpi_val : (π (W s)).1 = 1 := by
    have hlt := (π (W s)).isLt
    have hval_ne : (π (W s)).1 ≠ 0 := fun hv ↦ hpi_ne (Fin.ext hv); omega
  have hprefW' : List.infPrefix W' (1 + r) = π (W s) :: List.replicate r 0 := by
    rw [← List.infSlice_zero_left, List.infSlice_comp, infSlice_shiftWord,
      Nat.add_zero, hslice_succ, List.map_cons, List.map_replicate, Equiv.swap_apply_left]
  rw [Nat.add_comm 1 r] at hprefW'
  have hprefV : List.infPrefix V (r + 1) = 1 :: List.replicate r 0 := by
    rw [List.infPrefix_comp, hprefW', List.map_cons, List.map_replicate, hpi_val, Fin.val_zero]
  rw [hprefV, List.reverse_cons, List.reverse_replicate]

/-! ### Huffman-packed backtracking certificates -/

private def huffRoot : HTree := let l := HTree.leaf; let f := HTree.fork
  (f (l 0) (f (f (l 133) (f (l 130) (f (f (l 3) (l 2)) (f (l 328) (f (f (l 199) (f (l 153) (l
  157))) (f (f (l 211) (l 458)) (f (f (f (f (f (l 282) (l 353)) (f (l 358) (l 471))) (l 69)) (f
  (l 222) (l 1282))) (l 653)))))))) (f (f (f (f (f (l 137) (f (f (l 154) (f (l 272) (f (f (f (l
  482) (l 599)) (l 161)) (l 9)))) (l 68))) (l 194)) (l 1)) (f (f (l 142) (f (l 143) (f (l 147) (f
  (l 152) (l 7))))) (f (f (l 135) (l 145)) (f (l 386) (f (l 149) (l 151)))))) (f (f (f (f (f (l
  200) (l 207)) (f (f (f (l 339) (l 898)) (f (f (l 213) (l 1538)) (f (f (l 164) (l 348)) (f (l
  349) (l 352))))) (l 141))) (l 131)) (f (f (l 140) (l 514)) (f (f (f (l 150) (f (l 158) (f (f (l
  783) (f (l 743) (l 160))) (l 159)))) (f (l 148) (f (l 337) (f (l 220) (l 276))))) (l 263)))) (f
  (f (f (f (f (l 209) (f (f (l 341) (l 1154)) (l 66))) (l 138)) (l 134)) (f (f (f (f (l 274) (l
  210)) (f (f (l 156) (l 343)) (f (l 913) (f (l 285) (f (l 162) (l 214)))))) (l 258)) (l 144)))
  (f (f (f (l 146) (l 132)) (f (f (f (f (f (f (l 218) (l 283)) (f (l 284) (l 286))) (f (f (l 536)
  (f (l 163) (l 165))) (f (f (l 168) (l 216)) (f (l 225) (l 238))))) (l 393)) (l 770)) (f (l 523)
  (l 588)))) (f (l 198) (f (l 642) (f (l 6) (f (l 718) (f (l 155) (l 212))))))))))))
private def certOneFour : List ℕ := [
  0x9a6d35feb7a1956bfcd61da5a6da6daff536dc337d6369ab4370edf58d1b69b6faf0c69aff5369ab45b4d5a5a6ad,
  0x26bfcd538769beb5a6ad2dc336df58d2da6faf0d69aff34ada6ad2d356969a6ada6dbebc3346bfcda6ad2d7f8db4d,
  0x4d37d76e18d5b49a7fda5aa68db43569b6daa69bebb70cd17fda6ad0db5feb4db6d26bfc6dbd0ca7f9a370ed0d36d,
  0x26daa6db6e1facd3fed268db47f8d370ed36d26daff7431aa7fda6ad0db6d36dc3f58d7fdab69b87eb5a4d1b686ad,
  0x6d7f9b69a5feb4de86b546b0cdb4356db7d66e18db5fe6d5346da1ab5fe69a6dc336df58d2da61da6fad69ab4b6d,
  0x6df59b6e1ad5268d7fda29ab4dc3f5ad7f9b6da6db87eb134a6da1a36d0d5a69b69aa69b5fe6bd78769ab4b4d7fad,
  0x3eb3fed36d26e1dbeb1a356d2d35686da69ab6daff26b0edf59a36d1feb4dc335ff69a69b5fee86b4d55a6ad2db4d,
  0x26db69b6ada5fe68dc3f5da6ad0d7f8db70dff6da6da5fe37a18db5468db4b54df5da6e1adb4a9a7f9b6868db70cd,
  0x6d]
private def certTwoTwo : List ℕ := [
  0x3878787a93f70d8782e1ec39fb86c3c30fc3f0e7e986561e1e187e1cfd170f61987ae18c3f0e7e8b87b0cc3f0cc3c,
  0x70f]
private def certThreeTwo1 : List ℕ := [
  0xce314c4e998e615313528e61531359ace314c4e6e60cc46666d3a6639854c293135331359c62989d331cc2a616626,
  0x66b359c62989cdaa60aa62718ccda74cc730a9852626b38c53135]
private def certThreeTwo3 : List ℕ := [
  0xceac38e2bc76b18984ccebca0c9193762ae6d38b14ef305983af3308c5325ee558af265df8aecae458c4c27116313,
  0x8da74e3519eb98f1e60a2e60ed45e605863995781a60a33052be6138ca75e50648c765335e1c1b4e2e28fc29992f7,
  0x176a8705863c7982bbcc26ecb84a7e08b3259832c8c5de6139b9c6a7e22d7464194af9814c0cdf91d8c64c233338e,
  0x19c6a33ce3557]
private def certThreeTwo4 : List ℕ := [
  0x33c9fd4b21302c8e40e273a63c510a3e42608c40e274cc653f123519eb96b145876a2e2bfba85d980c78a2163213,
  0x250642e3b26f9b4e8fee36c5170a570afc7f9d331943e25b7431e28852c84c0b32075e679179ef135e50642c7b6f,
  0x2eab1b637939fae3f290787f20e29647d1388b18766026bca0c85937e762ae6d3a3fb8b58a2c287ba794e7fb859af,
  0xa8e826bca0c85937e762ae6d3a3fb8b58a2c280f7f981778389d331943e246ab67431e28858c84c0a5f89cf97ea15,
  0x4458c7708c8d794190b8eca60e35e1e7937e67d17f07d39ec2f18f1442964260369d1fdc6d8a2e147f3cabce7cbf,
  0x11f61607819e2353f116b9870585dc0bf049cf97e2aeadb8bc4e6ed82ac16577e530e273e41e7f0bc0838bbc1e27,
  0xce7eb8594b589cf97ea3f8de52c9ec4e22c60b812cc81d7956118a3c4e6e64b28ac793d89c7dfc82f0df5d5be6c5f,
  0x257ac8e8f26375b12b74508ee9f4c048f26fd193b2e0a60e26bca0c8d65750b06d3bb95628bb302842ce7cbf50ba,
  0x2fc49f4c137e775f8e4ae777142e094fe7dccf15cfc93e982bd671e252c1cbe4625627378e4ae3519c7dd64ff306f,
  0xf72c6f8b24fa60af565dca16096281ca65594e8cf11a9fd5eab79cde392b8d44cddbc91cee9f4c048f2d92b745085,
  0x4dd705dbf983784ecc0fd53ae6787e52eb6c9ac4e6e6df33c43ab881e602ec1618cee06788d4679f7246aaeed50f3,
  0x1998ca2b1e45c4e0e558a992ca7f7eaaea5d6d926e2736df05d85e8582f033c772296ad64f627]
private def certThreeTwo5 : List ℕ := [
  0x23a6782fbaf06e1f9e7a43c49813df54f631c7e18ca2b1e4e89c1cc723957818d2f0296e0b86782af031740a2093,
  0x17f12604e3ef372199e4eabe01f28824c0255b13c2077d2316fef3cf5fc49813abea209300c73255db68c53afbf,
  0x43b51715fdd433c9d3f99de4fab3b9496fc2647c9fb61745997559f8fe399e50fd3f1b8fad47077d1ec5bfbcfb43,
  0x476afb0accf211cfc7d496fc37bfe4126018e77d2dfe5e7b0abc0c44702b783d2786329f891a8cf5cc78e5b7028b,
  0x428824c09d3255d8c5326be9e6ffbbb78c77d063e8e056f47ff1ac747c21faf2d8bf7593cf7be24c09dffb8b33d7,
  0x6710b3bcf3d7f992aec629935f1a3bff8d63a3e13ad6ddf0fb1e93c3194fc4b75e3e23ee9afffbff3abe4126018dd,
  0xa92f65e2710c24c01b8918addc4f92c55432ac17af15dbf389f617dcae65d27dfcfb078a5befc3be24c02efc57657,
  0xbaacfd56c19e097b9562bc992aeadb87ee99a1fdc5b172bb265b742f86b16521d7138968603f679ecc88f85f0f6de,
  0x8118a64abb6d18abe4bdd5e1757616bfd2711ff9ede79ebff3a67be9e3adf88bd18dd0a20930379f96250f87e18ca,
  0x6793aaf807ca209300956c4f081d799e45e66d9bc4d794190b1edbe793ff37297816478c40e273a63c510b71fdf53,
  0x111bc740b32eab3f1fc733c9eedabfe4e748de8fc6e3eb32eab54755b13c2077d1ec5bfbcfb437f12604e3ef37219,
  0x970a570afc7f5991ba7840ebccf22f336cde266e48e9ce98f1447371fd2f24c08c40e274cb5a7863287c4b6e863c5,
  0x8145850f74f2992ab72161eb7f74f27ffea8f8389c5cc78a21ff86e79d4c09fee166bca0c85c764df369d1fdc6d8a,
  0x9af35c63b29929bc63f2dbe13fce8f24365e15f614de9b9b70071af0ea181b4e8fee2acb06a1e0a2e14ee2d9d126,
  0x77a58319ee8f6ce8930145851d0d69d8e56e43067414412603f3b157369d1fdc632c18cf992f7187a21bd9d08bceb,
  0x923264a8f9230f45c3bac9e532fe03df6df7f3cabbbcc0deefce2e63c510bd0dcf3b2f9b6a0c919bf5d8ab9b4e1b9,
  0xa975e1c2710b8fc2bebbcb7ab4cb6e4f92ddf05df8aecaf38859de79ebf8930276398edef033a0a2093009af283,
  0x24c09c4de4f2746e7a65d27cbf156aefca4b8dced0e1fd20e2ef2dd66fc395d95df603c2710b1fc37f714978e77df,
  0x4295e27dd3f5c7e525d7b8dc71c578ecfe79ef7c4980fe41c52c8b5ee558af26a1a7dbe4395d95cbd02f9e7bfdde1,
  0x45103e4bf3027cbf50abaac6d88f332f7f2f52fbbc27fbc8fbe65d1fc5d60fa7139b8ac0e386d39598e5f062c14b7,
  0x13d96b145850f74f2992ab72161ebfa02f16bd50642e3b26f9b4e4dcdb145c295c2bf1fdbd0878155c6207138b98f,
  0x4fe3bb796a0c85c765df35e1e7937d68e0369cd66d8a2e147f3cabbbcc057e57e7dd0ef50642c99ef8fcec55cda7,
  0xbfe076f1b4edfbd0a57f1c27dd0955c62ee3788f88cdf672b31cbe0c5829ec295e1db64f2992aeadb8bc10c42c3d,
  0x2eb6b8c765325378c65ede9b9b70071af0ea181b4ede95658319f43d30145c29dc5b3a24c056f0a15992ec63f2c53,
  0x20e25a8324643bb1572842f4f20797f6a0c85c764df295c6f7f47d39ecc78a21ff82380da74798e1ebc0c67c5e43,
  0x4b1db84e1f09300838a5d78709c42e3f0992aeab1231f965d419231d8bf4f287fbae16efce6b31e2885e8dbcc027f,
  0x213885c7e12f893027cef157558db0f75e27dd3f5c7e56f8ff389f66f07adf7e65ad374be27ebe128e2bffdeadfd,
  0x8abc0c67db57fc56e84980ab61fa95833c12f79cdab071c578ee64abaac48cb676dc5e1f754978e77bf4838a5d787,
  0x206e3f37a5d4effaad87b0cf058e1f3f056e84980a1f0fcb12b787e18ca2ea7072b799bee38fc23e51a5e91c5c33c,
  0x35f74cf04bdd5e1757616affeb89c45e87d09e65fcf49e776f17bbe8319f6d4cc951fafba678221b9b8fa13d471f,
  0x4765325378c7e5b7c27f9d1e486cbc2bec29bd3736e00e35e1d430369d43cb853b8b6744980a2e147fdc14cc951f,
  0x12167f5476ee5e0b74e2e63c510bd0dcf05e9800e35e1d430369d1fdc55960c67cc97b8c3d10dece845e8c8d79ae3,
  0x4b6f84ff3a3c90d7a0c67c5e4375b5c632f7716ce893015f614de0f4f2992bcdc8587a7f07d77c3e99af851c77a83,
  0x1afcc036e2f51d0a3fbd5a65b73be2efc576579c42c3e84ec72d76f7819d05104981191af2832463b2992ab72463f,
  0x84e2171f84cb5fff4be27c9f46da7dd3f5c7e525dd67676e0fe41c5de96434d434fb7c872bb2b97a2fd09c4de7b7,
  0x87c24c020e2ef2d7b9562bc6fc395d95df603c2710b3b9b9e7f525e39dcc90ed9db717ad1c13e77bbe0838a5d787,
  0xceac38e2bc7687099749f20f3f85e6e7bfaa4bc73bef90b8fc2648793f5f0947177bbd588beedcaecaf38858bf427,
  0x4190b27df3f3b157369cf65ac516143efb7051f07138b98f1446f1d04f97e2aeadbee27376c1560bd78aefca4baf7,
  0x53c9ffb8b22d4190b8eca67be038d78782f81b4e6b36c5170a3f0bc15f93255d5626f3ff8db7b757c87827dd0ef5,
  0x2dbbb6e2fd17c7470358b290eb89c47591784e6ed82461e8acc97633ffabfedd8e13ee84a3fdc4e6c7c1de31ebc77,
  0x44714c03d2786329f8943d6ca7428414c0ef0e0c658518f740a113255d5b70fdd325687cf6c2462b7716c5caec99,
  0x114c0766396094e81f0ef2a2f5b1d36e2980ed45edf75719b73a64873bff71667ae3b57db2f05605f04bcadef785f,
  0xaf42b7bdcbe3fffcd65b743e408e29807a4f0c653f123519eb98fec28b6b9997df9733c3d716528be62fefd748fd,
  0x89af283246175e3fb8c7f6145adb70285fb58581b4e993bd3bff71667ae3b57d92feeae323765e28414c05605f063,
  0x2f62dba7b3784ff72aeab1b6372cf5adff1053023cc8e71c369cacc7bd0a31f4bc0a2dc6f99747f10707d388b7158,
  0x13d8ccc9fb6f7f369c4bcbd88e050d477dbd9bc27fb957fd1e4687b37a5e145b81badc56046e1b4eb6e850829817d,
  0x971f846664abaac48cdefe6d3a3cc6bd0a2f6238142b325d8cdebffbc6d3b79797fa3814afe384fba12ddbc47fecb,
  0x1360ef28ac791713d7c7fffd7e5c7e8b90650b1bcedc0cf07d1f3bfbc8dca105300bae5ec87033c3f23b8c83285c1,
  0x8a10afe8cab745082980667ba79b06328ac793589f7cdd9e6c3f81e452d5ac89789cdd70df0b20ca7d8207ccfb74f,
  0x71ebe559bef434720a60284288ef6225e9cdbf8de7d9053009187a2c3f0f8b7adc947c7af95ff25bf08dd10530,
  0x252eb6c9ac77c5d82e41942c6f1f40cf11a9dee57adf49193255db69cd8dc9c5fdef7f67bbeaa3fd87c5bd6e7c5f,
  0xef6ba975b649b89e6861760b906517a0b2fd033c772296ad64f627fe85dbb702c8329bc1147af94c01f9f75733c3f,
  0x4fb0581e06788d4fc45ae5dc384641942c103cc95741efb623163897cd6e89e6c1de5158f22e275bcdd9e6c12ca7f,
  0x26c1de5158f22e27af9bd9f77f4fca45f2ec1720ca163797e819e2351f43e2ff5bc8dca1053037d756f9760b9065,
  0x5fc2df2cfc234dc414c02ec46d67582eb22f09e103af87118a3c4e6e65dee4f360965158f27b138fbf91f6665f4f,
  0x4a5ac4cba4f97ea3f8de52c9ec4e25b0b812ccbb6fba9759d0f9e1032c562de89cda870eae2076dd37de2fdab2f27,
  0xc641942e0b3f08cab7450829804bbb15e87d08cdf5ec6d39ecc7db74530141f1ddd9c41f31c27cbf50ba9f74fd70b,
  0x17fe2997ff78076f46d3b7a57ed7c0a11df8dd10530142b5f9f74255718bec4e6cb5ae8c8328ffc103ef57fcfdbb,
  0x8a2f403c5bd39bde0efe530096fc2374414c05085992ec63f2c532fe03b78da76f20fc75b8fa90f9cdbddf409187d,
  0x9232ba858369ddcc6ac28bb3ec78d46774ee57accbb6c4789ed39b7bbe81232be21664bb18fcb14cbf80ede369ddf,
  0x2992aeab1231f965d419231dbec13fce8f3190c2888f3ec75bbfe42cfbe078b7bec4b7e11ba20a6029bc0389af283,
  0x10f8b7adcbb3ec7af97d1de5e2de9cdef7fc37a1a39053014214477b112f4e6dfc6f3ec8298048c3d161fa32765c1,
  0x9dd3ebe94c02464c9576da73637256b71b96eb4bf66e9cde3948e048f1ff508ee9f6f7bfb3ddf53256a3a30f458fb,
  0x857accbb6c47894b072f9189589cde392b8d4671f7593fba5303795eb23923c992aedb3fe23587a2c0dd6c4add142,
  0x679bf81e2ccf5c6f8afec6f281e532ffe7af9ffc6b0fa3e6fefad903e49f36e03d278fceebf1c95ceee285c129ff7,
  0x87a4f1f9dd7e390dfb8a1704a7e17857aade7378e4ae3519ccdcde48e774fa97cc024796c95ba2842bf127ce8264b,
  0x131cb04a3ebf97fd8776372e094fdcbc1590fc93ef6e09e6c15653a33c46a7f992e79bf81e2ccf5c6f8afec6f2bbe,
  0x155776a8750c2bd597728583196140e5323f3ccbf9e93cee2ccf5c76a76ee5e0af783bc51472afcf88781f973df3b,
  0x13a1420a6019e23519e677cefea3e94cef67af9ffc6b1d1f37ff7befcedd65c129fb9785b207c93e11c07a4f3b923,
  0x55c40fdf07ef17ed49794789dfc2df2cfc3ecadca105300bb05c832858259de6ecf361fddd5907a59b66d3a2fb65,
  0x81dfc0667ba79b07ecaef8cf0fc8efec83285c167e1bcab745082980fd53eeae6787e52eb6c9ac4e6e6a19be67887,
  0x2557c6788d4ead90bbd5eca3c4e6e65dee4f3609657f77d756f9760b90653ec1607819e02f22d72ee1c17a41942c1,
  0xbbef0f4b2b728414c033c772296ad64f627375c176ffbf1aa1c587bf647ca105300b20ca6f04ecfa665f4f360ef,
  0x87e49f3a09e6c18ca2b1e45c4e0e63561537679b04b29fdfaaba975b649b89cdb7c1760b906517a0b05f37679b1fd,
  0x4c72c12bb9564dfe79b1dc599c1ff75ddaa1dbe0eb2c6f281ca7fd9e6c05e7f03c93e74a6043bb1b9704a7f5c159,
  0xc3d71650394fbe07ef3eccefe37d4febcfbbcc07591bc93e9997df97dfac72c129d03e45f6c756e32add1420a603b,
  0x27fa7a4f02f2f6bbb543b7e7ca1cc02196096281c9fc267be9e3f3b759704a7f5e7dde605b215f893e97e603f2e67,
  0xabbe1d98e582577de7f2cce0ffbaeed50edf0759637940e5fd08776372e094feb82b21f927c43c13cd874cf1bccf3,
  0x2eefd14be0e93cd85e958f22e27ef9be0bff607da3cc033c3ae1c587b191f28414c08c83296c14cd7df9733c3d716,
  0xab8eb20b24f9b72980af7831ef0a754b59976da17dd68bdd1c13c206591886e27375c176fe64aba0c862dc58e276b,
  0x1992ae83df6c462c713ccbf9e93cee2ccf5c76a7e5d3efbb967d99dbe]

private def checkCert (k forbidRun fuel : ℕ) (alph cert w : List ℕ) : Bool :=
  (verifyNodeU k alph (mkU forbidRun) (mkU fuel) w (unpackCert huffRoot (mkU 520) cert)).1
private lemma checkCert_sound {k forbidRun : ℕ} {alph : List ℕ} {V : ℕ → ℕ}
    (halph : ∀ n, V n ∈ alph) (hAvoid : InfiniteWord.AvoidsHalfFlips k V)
    (hNoRun : 1 ≤ forbidRun → ∀ c ∈ alph, ¬ List.IsFactorOfInf (List.replicate forbidRun c) V)
    (fuel : ℕ) (cert w : List ℕ) (h : checkCert k forbidRun fuel alph cert w = true) (m : ℕ) :
    (List.infPrefix V m).reverse ≠ w := by
  have hNoRunU : 1 ≤ (mkU forbidRun).length →
      ∀ c ∈ alph, ¬ List.IsFactorOfInf (List.replicate (mkU forbidRun).length c) V := by
    rwa [length_mkU]
  exact verifyNodeU_sound halph hAvoid hNoRunU
    (mkU fuel) w (unpackCert huffRoot (mkU 520) cert) h m
private lemma false_of_checkCert_head {k q forbidRun fuel : ℕ} {alph cert : List ℕ}
    {W : ℕ → Fin q} (hq : 0 < q) (halph : ∀ x : Fin q, x.1 ∈ alph)
    (hW : InfiniteWord.AvoidsHalfFlips k W)
    (hNoRun : 1 ≤ forbidRun → ∀ c ∈ alph,
      ¬ List.IsFactorOfInf (List.replicate forbidRun c)
        (Fin.val ∘ (Equiv.swap (W 0) ⟨0, hq⟩ ∘ shiftWord W 0)))
    (hdie : checkCert k forbidRun fuel alph cert [0] = true) : False := by
  let π : Fin q ≃ Fin q := Equiv.swap (W 0) ⟨0, hq⟩
  let W' : ℕ → Fin q := π ∘ shiftWord W 0
  let V : ℕ → ℕ := Fin.val ∘ W'
  have hV : InfiniteWord.AvoidsHalfFlips k V :=
    ((avoidsHalfFlips_shiftWord 0 hW).comp_injective π.injective).comp_injective Fin.val_injective
  have hpref : (List.infPrefix V 1).reverse = [0] := by
    have hV0 : V 0 = 0 := by simp [V, W', π, shiftWord, Equiv.swap_apply_left]
    rw [List.infPrefix_one, List.reverse_singleton, hV0]
  exact checkCert_sound (fun n ↦ halph (W' n)) hV hNoRun fuel cert [0] hdie 1 hpref
private lemma die14 : checkCert 1 0 10 [0, 1, 2, 3] certOneFour [0] = true := by decide +kernel
private lemma die22 : checkCert 2 0 9 [0, 1] certTwoTwo [0] = true := by decide +kernel
private lemma die32_1 : checkCert 3 3 16 [0, 1] certThreeTwo1 [0] = true := by decide +kernel
private lemma die32_3 : checkCert 3 4 25 [0, 1] certThreeTwo3 [0, 0, 0, 1] = true := by
  decide +kernel
private lemma die32_4 : checkCert 3 5 35 [0, 1] certThreeTwo4 [0, 0, 0, 0, 1] = true := by
  decide +kernel
private lemma die32_5 : checkCert 3 6 56 [0, 1] certThreeTwo5 [0, 0, 0, 0, 0, 1] = true := by
  decide +kernel

/-! ### Alphabet-size and period optimality theorems -/

/-- Over a `4`-letter alphabet, `1`-half-flips are unavoidable (every quaternary word of length
`10` contains a `1`-half-flip). -/
theorem not_isHalfFlipAvoidable_one_four : ¬ InfiniteWord.IsHalfFlipAvoidable 1 4 := by
  rw [InfiniteWord.isHalfFlipAvoidable_iff]; rintro ⟨W, hW⟩
  exact false_of_checkCert_head (by omega) (fun x ↦ by have := x.isLt; simp; omega)
    hW (fun h ↦ by omega) die14

/-- Over any alphabet of size `q ≤ 4`, `1`-half-flips are unavoidable. -/
theorem not_isHalfFlipAvoidable_one_of_le_four {q : ℕ} (hq : q ≤ 4) :
    ¬ InfiniteWord.IsHalfFlipAvoidable 1 q :=
  fun h ↦ not_isHalfFlipAvoidable_one_four (h.mono_right hq)

/-- Over a `3`-letter alphabet, `1`-half-flips are unavoidable. -/
theorem not_isHalfFlipAvoidable_one_three : ¬ InfiniteWord.IsHalfFlipAvoidable 1 3 :=
  not_isHalfFlipAvoidable_one_of_le_four (by omega)

/-- Over a `2`-letter alphabet, `2`-half-flips are unavoidable (every binary word of length `9`
contains a `2`-half-flip). -/
theorem not_isHalfFlipAvoidable_two_two : ¬ InfiniteWord.IsHalfFlipAvoidable 2 2 := by
  rw [InfiniteWord.isHalfFlipAvoidable_iff]; rintro ⟨W, hW⟩
  exact false_of_checkCert_head (by omega) mem_binary_alph hW (fun h ↦ by omega) die22

/-- Over any alphabet of size `q ≤ 2`, `2`-half-flips are unavoidable. -/
theorem not_isHalfFlipAvoidable_two_of_le_two {q : ℕ} (hq : q ≤ 2) :
    ¬ InfiniteWord.IsHalfFlipAvoidable 2 q :=
  fun h ↦ not_isHalfFlipAvoidable_two_two (h.mono_right hq)

/-- For every period threshold `k ≥ 1` and alphabet size `q ≤ 1`, `k`-half-flips are unavoidable
(every infinite word over `Fin 1` begins with the period-`k` square `0^k ++ 0^k`). -/
theorem not_isHalfFlipAvoidable_of_pos_of_le_one {k q : ℕ} (hk : 1 ≤ k) (hq : q ≤ 1) :
    ¬ InfiniteWord.IsHalfFlipAvoidable k q := by
  intro h; have h1 := h.mono_right hq; rw [InfiniteWord.isHalfFlipAvoidable_iff] at h1
  rcases h1 with ⟨w, hw⟩
  have hpref : List.infPrefix w (2 * k) = List.replicate k 0 ++ List.replicate k 0 := by
    rw [← List.replicate_add, ← Nat.two_mul]
    exact List.ext_getElem (by simp) fun j _ _ ↦ Subsingleton.elim _ _
  have hne : (List.replicate k (0 : Fin 1)) ≠ [] := by simp; omega
  have hsq : List.HasHalfFlipOfPeriod k (List.infPrefix w (2 * k)) := by
    rw [hpref]; simpa using List.hasHalfFlipOfPeriod_of_square_infix (u := List.replicate k 0)
      hne ⟨[], [], by simp⟩
  exact List.avoidsHalfFlips_iff.mp
    (InfiniteWord.avoidsHalfFlips_iff_forall_infPrefix.mp hw (2 * k))
    (hsq.containsHalfFlip le_rfl)

/-- Over a `1`-letter alphabet, `4`-half-flips are unavoidable. -/
theorem not_isHalfFlipAvoidable_four_one : ¬ InfiniteWord.IsHalfFlipAvoidable 4 1 :=
  not_isHalfFlipAvoidable_of_pos_of_le_one (by omega) le_rfl

/-- Over a `2`-letter alphabet, `3`-half-flips are unavoidable (every binary word of length `65`
contains a `3`-half-flip). -/
theorem not_isHalfFlipAvoidable_three_two : ¬ InfiniteWord.IsHalfFlipAvoidable 3 2 := by
  rw [InfiniteWord.isHalfFlipAvoidable_iff]; rintro ⟨W₀, hW₀⟩
  have hNo6 : ¬ HasMonoRun 6 W₀ := not_hasMonoRun_six_of_avoids_three hW₀
  by_cases h5 : HasMonoRun 5 (shiftWord W₀ 1)
  · rcases normalize_preceded_run hW₀ hNo6 h5 with ⟨V, hVlt, hVAvoid, hVNo6, hV5⟩
    exact checkCert_sound hVlt hVAvoid (fun _ ↦ hVNo6) 56 certThreeTwo5 [0, 0, 0, 0, 0, 1]
      die32_5 6 hV5
  · let W₁ := shiftWord W₀ 1; have hW₁ := avoidsHalfFlips_shiftWord 1 hW₀
    by_cases h4 : HasMonoRun 4 (shiftWord W₁ 1)
    · rcases normalize_preceded_run hW₁ h5 h4 with ⟨V, hVlt, hVAvoid, hVNo5, hV4⟩
      exact checkCert_sound hVlt hVAvoid (fun _ ↦ hVNo5) 35 certThreeTwo4 [0, 0, 0, 0, 1]
        die32_4 5 hV4
    · let W₂ := shiftWord W₁ 1; have hW₂ := avoidsHalfFlips_shiftWord 1 hW₁
      by_cases h3 : HasMonoRun 3 (shiftWord W₂ 1)
      · rcases normalize_preceded_run hW₂ h4 h3 with ⟨V, hVlt, hVAvoid, hVNo4, hV3⟩
        exact checkCert_sound hVlt hVAvoid (fun _ ↦ hVNo4) 25 certThreeTwo3 [0, 0, 0, 1]
          die32_3 4 hV3
      · let W₃ := shiftWord W₂ 1; have hW₃ := avoidsHalfFlips_shiftWord 1 hW₂
        exact false_of_checkCert_head (by omega) mem_binary_alph hW₃
          (fun _ ↦ no_run_transfer (Equiv.swap (W₃ 0) 0) h3) die32_1

/-- For every period threshold `k ≤ 3`, `k`-half-flips are unavoidable over a `2`-letter
alphabet. -/
theorem not_isHalfFlipAvoidable_of_le_three_two {k : ℕ} (hk : k ≤ 3) :
    ¬ InfiniteWord.IsHalfFlipAvoidable k 2 := by
  intro h; rcases k with _ | k'
  · rw [InfiniteWord.isHalfFlipAvoidable_iff] at h; rcases h with ⟨w, hw⟩
    have h1 := InfiniteWord.isHalfFlipAvoidable_iff.mpr
      ⟨w, InfiniteWord.avoidsHalfFlips_zero_iff_one.mp hw⟩
    exact not_isHalfFlipAvoidable_three_two (h1.mono_left (by omega))
  · exact not_isHalfFlipAvoidable_three_two (h.mono_left hk)

end Papers.arxiv_2605_18811

end
