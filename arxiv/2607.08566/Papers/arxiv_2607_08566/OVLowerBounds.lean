module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08566.OVStreaming
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1 (Part 2): Lemma 5 (OV-Indexing Lower Bound under OVH)

This module formalizes **Lemma 5** (`main.tex:318-320`, recalling [Equi et al., 2020/2023]) of
Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*
(`arXiv:2607.08566`), showing that under `Cslib.Complexity.OVH`, no multi-query OV index with
polynomial preprocessing of `X` can answer queries in time `O(|X|^α |Y|^β)` with `α < 1` or
`β < 1`.

We also provide an explicit polynomial-time multi-tape Turing-machine non-vacuity witness
(`exists_hasMultiQueryIndex_ov_poly`) demonstrating that `HasMultiQueryIndex` is genuinely
inhabited on `OV`.

## Main results

* `Papers.arxiv_2607_08566.decidableInTimeO_OV_of_ovIndex`: unconditional transfer from a
  sublinear-exponent OV multi-query index (`α < 1 ∨ β < 1`, polynomial preprocessing) to a
  subquadratic `OV` decider.
* `Papers.arxiv_2607_08566.lemma_ov_indexing_lower_bound`,
  `Papers.arxiv_2607_08566.lemma_ov_indexing_lower_bound_bare`: Lemma 5 under
  `Cslib.Complexity.OVH`.
* `Papers.arxiv_2607_08566.exists_hasMultiQueryIndex_ov_poly`: concrete multi-tape Turing
  machine witnessing non-vacuity of `HasMultiQueryIndex` on `OV`.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.Complexity Turing.MultiTapeTM

section Lemma5

private lemma listMax_le_of_forall {α : Type*} {f : α → ℕ} {l : List α} {m : ℕ}
    (h : ∀ x ∈ l, f x ≤ m) : listMax f l ≤ m := by
  induction l with
  | nil => simp [listMax]
  | cons a rest ih =>
    simp only [listMax, List.map_cons, List.foldr_cons]
    exact Nat.max_le.mpr ⟨h a (by simp), ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)⟩

private def encSingletonMapInput : List (List Bool) ↪ List Bool where
  toFun Y := encPair encUnit (encList encBits) ((), Y)
  inj' _ _ h := congrArg Prod.snd ((encPair encUnit (encList encBits)).injective h)

private lemma length_encList_mapSingleton_le (Y : List (List Bool)) :
    (encList (encList encBits) (Y.map fun y ↦ [y])).length ≤ 3 * (encList encBits Y).length := by
  induction Y with
  | nil => simp
  | cons y rest ih =>
    simp only [List.map_cons, encList_cons, encList_nil, List.append_nil, List.length_append,
      length_frame]
    omega

private lemma exists_computableInO_mapSingleton :
    ∃ D : ℕ, ComputableInO (fun Y : List (List Bool) ↦ Y.map fun y ↦ [y])
      (encList encBits) (encList (encList encBits))
      (fun Y ↦ (encList encBits Y).length + (Y.length + 1) * (listMax List.length Y + 1) ^ D)
      (fun Y ↦ (encList encBits Y).length + (Y.length + 1) * (listMax List.length Y + 1) ^ D) := by
  have hnext : ComputableInPolyTime (fun _ : Unit × List Bool ↦ ())
      (encPair encUnit encBits) encUnit := ComputableInPolyTime.const ()
  have hemit : ComputableInPolyTime (fun p : Unit × List Bool ↦ [[p.2]])
      (encPair encUnit encBits) (encList (encList encBits)) := by
    open ComputableInPolyTime in
    have hy := snd encUnit encBits
    exact (cons (encList encBits)).comp (((cons encBits).comp (hy.prod (const []))).prod (const []))
  have hstream_eq : ∀ Y : List (List Bool),
      encList (encList encBits) (Y.map fun y ↦ [y]) =
        streamEmit (fun _ : Unit × List Bool ↦ ())
          (fun p ↦ encList (encList encBits) [[p.2]]) () Y := by
    intro Y
    induction Y with
    | nil => rw [List.map_nil, encList_nil, streamEmit]
    | cons y rest ih =>
      simp only [List.map_cons, streamEmit, encList_cons, encList_nil, List.append_nil, ih]
  obtain ⟨cS, dS, hst⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encBits) (encS := encUnit) (encB := encList encBits)
    (encIn := encSingletonMapInput)
    (init := fun _ : List (List Bool) ↦ ())
    (elems := fun Y : List (List Bool) ↦ Y)
    (fun _ ↦ rfl) hnext hemit hstream_eq
    (lMax := fun Y ↦ listMax List.length Y + 1)
    (fun _ _ _ ↦ by simp [encUnit_apply])
    (fun Y j hj ↦ by
      have hmem : Y[j] ∈ Y := List.getElem_mem hj
      have := le_listMax (f := List.length) hmem
      rw [encBits_apply]; omega)
  have hIn_len : ∀ Y : List (List Bool),
      (encSingletonMapInput Y).length = (encList encBits Y).length + 1 := by
    intro Y; simp [encSingletonMapInput, encUnit_apply]
  have hmap_inO : ComputableInO (fun Y : List (List Bool) ↦ Y.map fun y ↦ [y])
      encSingletonMapInput (encList (encList encBits))
      (fun Y ↦ (encList encBits Y).length + (Y.length + 1) * (listMax List.length Y + 1) ^ dS)
      (fun Y ↦ (encList encBits Y).length + (Y.length + 1) * (listMax List.length Y + 1) ^ dS) := by
    refine ComputableInO.of_bounds hst (cS * (2 ^ dS + 2) + 4)
      (fun Y ↦ ?_) (fun Y ↦ ?_) (fun Y ↦ ?_)
    · have hpow : (listMax List.length Y + 1 + 1) ^ dS ≤
          2 ^ dS * (listMax List.length Y + 1) ^ dS := by
        calc _ ≤ (2 * (listMax List.length Y + 1)) ^ dS := Nat.pow_le_pow_left (by omega) dS
          _ = _ := Nat.mul_pow _ _ _
      set A := (encList encBits Y).length
      set B := (Y.length + 1) * (listMax List.length Y + 1) ^ dS
      have hmul : (Y.length + 1) * (listMax List.length Y + 1 + 1) ^ dS ≤ 2 ^ dS * B := by
        calc _ ≤ (Y.length + 1) * (2 ^ dS * (listMax List.length Y + 1) ^ dS) :=
              Nat.mul_le_mul_left _ hpow
          _ = 2 ^ dS * B := by dsimp only [B]; ring
      have h1 : 1 ≤ 2 ^ dS := Nat.one_le_two_pow
      rw [hIn_len Y]
      have hinner : A + 1 + (Y.length + 1) * (listMax List.length Y + 1 + 1) ^ dS + 1 ≤
          (2 ^ dS + 2) * (A + B + 1) := by
        have hexp : (2 ^ dS + 2) * (A + B + 1) =
            2 ^ dS * A + 2 * A + 2 ^ dS * B + 2 * B + 2 ^ dS + 2 := by ring
        omega
      calc cS * (A + 1 + (Y.length + 1) * (listMax List.length Y + 1 + 1) ^ dS + 1)
          ≤ cS * ((2 ^ dS + 2) * (A + B + 1)) := Nat.mul_le_mul_left cS hinner
        _ = (cS * (2 ^ dS + 2)) * (A + B + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ 4)
    · have hpow : (listMax List.length Y + 1 + 1) ^ dS ≤
          2 ^ dS * (listMax List.length Y + 1) ^ dS := by
        calc _ ≤ (2 * (listMax List.length Y + 1)) ^ dS := Nat.pow_le_pow_left (by omega) dS
          _ = _ := Nat.mul_pow _ _ _
      set A := (encList encBits Y).length
      set B := (Y.length + 1) * (listMax List.length Y + 1) ^ dS
      have hle1 : (listMax List.length Y + 1) ^ dS ≤ B :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hinner : (listMax List.length Y + 1 + 1) ^ dS + 1 ≤
          (2 ^ dS + 2) * (A + B + 1) := by
        have hmul : (listMax List.length Y + 1 + 1) ^ dS ≤ 2 ^ dS * B :=
          hpow.trans (Nat.mul_le_mul_left (2 ^ dS) hle1)
        have hadd : 2 ^ dS * B ≤ 2 ^ dS * A + 2 * A + 2 ^ dS * B + 2 * B + 2 ^ dS :=
          ((Nat.le_add_left (2 ^ dS * B) (2 ^ dS * A + 2 * A)).trans
            (Nat.le_add_right _ (2 * B))).trans (Nat.le_add_right _ (2 ^ dS))
        calc (listMax List.length Y + 1 + 1) ^ dS + 1
            ≤ 2 ^ dS * B + 2 := Nat.add_le_add hmul (by omega)
          _ ≤ 2 ^ dS * A + 2 * A + 2 ^ dS * B + 2 * B + 2 ^ dS + 2 := Nat.add_le_add_right hadd 2
          _ = (2 ^ dS + 2) * (A + B + 1) := by ring
      calc cS * ((listMax List.length Y + 1 + 1) ^ dS + 1)
          ≤ cS * ((2 ^ dS + 2) * (A + B + 1)) := Nat.mul_le_mul_left cS hinner
        _ = (cS * (2 ^ dS + 2)) * (A + B + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ 4)
    · exact (length_encList_mapSingleton_le Y).trans (Nat.mul_le_mul (by omega) (by omega))
  have hwrap : ComputableInO (fun Y : List (List Bool) ↦ Y) (encList encBits) encSingletonMapInput
      (fun Y ↦ (encList encBits Y).length) (fun Y ↦ (encList encBits Y).length) := by
    have h := (ComputableInO.constZero (encIn := encList encBits) (encMid := encUnit) ()).prod
      (ComputableInO.of_eq (f := fun Y : List (List Bool) ↦ Y)
        (encIn := encList encBits) (encMid := encList encBits) fun _ ↦ rfl)
    exact (h.mono 2 (fun _ ↦ by omega) (fun _ ↦ by omega)).of_enc_eq fun _ ↦ rfl
  refine ⟨dS, (hmap_inO.comp hwrap).mono 2 (fun _ ↦ by omega) (fun _ ↦ by omega)⟩

/-- Unconditional transfer for **Lemma 5** (`main.tex:318-320`, recalling
[Equi et al., 2020/2023]): any multi-query OV index with polynomial preprocessing of `X` and
query time `O((|X| + 1)^α (|Y| + 1)^β (d + 1)^e)` with `α < 1` or `β < 1` yields a genuinely
subquadratic `OV` decider. -/
theorem decidableInTimeO_OV_of_ovIndex {c e_d : ℕ} {α β : ℝ} (hαβ : α < 1 ∨ β < 1)
    (hIdx : HasMultiQueryIndex (fun X Y : List (List Bool) ↦ (X, Y) ∈ OV)
      (encList encBits) (encList encBits)
      (fun X ↦ ((encList encBits X).length + 1 : ℝ) ^ c)
      (fun X Y ↦ ((X.length : ℝ) + 1) ^ α * ((Y.length : ℝ) + 1) ^ β *
        ((OV.dim (X, Y) : ℝ) + 1) ^ e_d)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ e : ℕ, DecidableInTimeO OV encOV
      (fun p ↦ ((p.1.length + p.2.length : ℕ) : ℝ) ^ (2 - ε) * ((OV.dim p : ℝ) + 1) ^ e) := by
  set α₀ : ℝ := max α 0
  set β₀ : ℝ := max β 0
  have hα₀_nn : 0 ≤ α₀ := le_max_right α 0
  have hβ₀_nn : 0 ≤ β₀ := le_max_right β 0
  have hIdx₀ : HasMultiQueryIndex (fun X Y : List (List Bool) ↦ (X, Y) ∈ OV)
      (encList encBits) (encList encBits)
      (fun X ↦ ((encList encBits X).length + 1 : ℝ) ^ c)
      (fun X Y ↦ ((X.length : ℝ) + 1) ^ α₀ * ((Y.length : ℝ) + 1) ^ β₀ *
        ((OV.dim (X, Y) : ℝ) + 1) ^ e_d) := by
    refine hIdx.mono (fun _ ↦ le_rfl) (fun X Y ↦ ?_) (fun _ ↦ by positivity)
      (fun _ _ ↦ by positivity)
    have hX1 : (1 : ℝ) ≤ (X.length : ℝ) + 1 := by
      linarith [(Nat.cast_nonneg X.length : (0 : ℝ) ≤ _)]
    have hY1 : (1 : ℝ) ≤ (Y.length : ℝ) + 1 := by
      linarith [(Nat.cast_nonneg Y.length : (0 : ℝ) ≤ _)]
    have h1 := Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left α 0)
    have h2 := Real.rpow_le_rpow_of_exponent_le hY1 (le_max_left β 0)
    have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right h12 (by positivity)
  obtain ⟨gIdx, tIdx, cIdx, hgIdx, hgIdx_spec, htIdx⟩ := hIdx₀.exists_computableInO
  obtain ⟨Dc, hchunk_all⟩ := exists_computableInO_ovChunkList
  rcases hαβ with hα_lt | hβ_lt
  · -- Case 1: `α₀ < 1`. Partition `X` into chunks of size `g`, issue singleton queries `[y]`.
    have hα₀_lt : α₀ < 1 := max_lt hα_lt one_pos
    set q : ℕ := max 4 (4 * (c + Dc + 2))
    have hq1 : 1 ≤ q := by omega
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    obtain ⟨D', hchunks⟩ := hchunk_all q hq1
    obtain ⟨Ds, hmapS⟩ := exists_computableInO_mapSingleton
    have hqs : ComputableInO (fun p : List (List Bool) × List (List Bool) ↦ p.2.map fun y ↦ [y])
        encOV (encList (encList encBits))
        (fun p ↦ (encOV p).length + ((encList encBits p.2).length +
          (p.2.length + 1) * (listMax List.length p.2 + 1) ^ Ds))
        (fun p ↦ (encOV p).length + ((encList encBits p.2).length +
          (p.2.length + 1) * (listMax List.length p.2 + 1) ^ Ds)) :=
      hmapS.comp (ComputableInO.snd (encList encBits) (encList encBits))
    set tMax : List (List Bool) × List (List Bool) → ℕ := fun p ↦
      cIdx * (((ovChunkSize q p * (2 * OV.dim p + 1) + 1) ^ c) +
        p.2.length * (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * (2 : ℝ) ^ β₀⌉₊) *
          (OV.dim p + 1) ^ e_d +
        (2 * (ovChunkSize q p * (2 * OV.dim p + 1)) + 1 + 3 * (encList encBits p.2).length)) +
      cIdx
    have htMax : ∀ p X_i, X_i ∈ ovChunkList (ovChunkSize q p) p.1 →
        tIdx (X_i, p.2.map fun y ↦ [y]) ≤ tMax p := by
      intro p X_i hXi
      have hXi_len := (ovChunkList_mem_length_le (ovChunkSize_pos q p) p.1 hXi).2
      have hXi_sub : ∀ v ∈ X_i, v ∈ p.1 := by
        intro v hv
        rw [← ovChunkList_flatten (ovChunkSize_pos q p) p.1, List.mem_flatten]
        exact ⟨X_i, hXi, hv⟩
      have hXi_enc : (encList encBits X_i).length ≤ ovChunkSize q p * (2 * OV.dim p + 1) := by
        refine (length_encList_bits_le_of_forall_le fun v hv ↦ ?_).trans
          (Nat.mul_le_mul_right _ hXi_len)
        exact le_listMax (f := List.length) (List.mem_append_left p.2 (hXi_sub v hv))
      have hqs_enc := length_encList_mapSingleton_le p.2
      have hpair_enc : (encPair (encList encBits) (encList (encList encBits))
            (X_i, p.2.map fun y ↦ [y])).length ≤
          2 * (ovChunkSize q p * (2 * OV.dim p + 1)) + 1 + 3 * (encList encBits p.2).length := by
        rw [length_encPair]; dsimp only; omega
      have hsum_q : ((p.2.map fun y ↦ [y]).map fun Y ↦
            ((X_i.length : ℝ) + 1) ^ α₀ * ((Y.length : ℝ) + 1) ^ β₀ *
              ((OV.dim (X_i, Y) : ℝ) + 1) ^ e_d).sum ≤
          (p.2.length : ℝ) * (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * (2 : ℝ) ^ β₀⌉₊ : ℝ) *
            ((OV.dim p : ℝ) + 1) ^ e_d := by
        rw [List.map_map]
        have hterm : ∀ y ∈ p.2,
            ((X_i.length : ℝ) + 1) ^ α₀ * (([y].length : ℝ) + 1) ^ β₀ *
              ((OV.dim (X_i, [y]) : ℝ) + 1) ^ e_d ≤
            (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * (2 : ℝ) ^ β₀⌉₊ : ℝ) *
              ((OV.dim p : ℝ) + 1) ^ e_d := by
          intro y hy
          have hdim_le : OV.dim (X_i, [y]) ≤ OV.dim p := by
            simp only [OV.dim]
            refine listMax_le_of_forall fun v hv ↦ ?_
            simp only [List.mem_append, List.mem_singleton] at hv
            rcases hv with hv | rfl
            · exact le_listMax (f := List.length) (List.mem_append_left p.2 (hXi_sub v hv))
            · exact le_listMax (f := List.length) (List.mem_append_right p.1 hy)
          have hXle : ((X_i.length : ℝ) + 1) ^ α₀ ≤ ((ovChunkSize q p : ℝ) + 1) ^ α₀ := by
            apply Real.rpow_le_rpow (by positivity) _ hα₀_nn
            exact_mod_cast Nat.add_le_add_right hXi_len 1
          have hceil := Nat.le_ceil (((ovChunkSize q p : ℝ) + 1) ^ α₀ * (2 : ℝ) ^ β₀)
          have h1 : ((X_i.length : ℝ) + 1) ^ α₀ * (([y].length : ℝ) + 1) ^ β₀ ≤
              (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * (2 : ℝ) ^ β₀⌉₊ : ℝ) := by
            simp only [List.length_singleton, Nat.cast_one]
            have h2eq : (1 : ℝ) + 1 = 2 := by norm_num
            rw [h2eq]
            exact (mul_le_mul_of_nonneg_right hXle (by positivity)).trans hceil
          have h2 : ((OV.dim (X_i, [y]) : ℝ) + 1) ^ e_d ≤ ((OV.dim p : ℝ) + 1) ^ e_d := by gcongr
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        have hsum_le : ∀ (ys : List (List Bool)) (B : ℝ), (∀ y ∈ ys,
            ((X_i.length : ℝ) + 1) ^ α₀ * (([y].length : ℝ) + 1) ^ β₀ *
              ((OV.dim (X_i, [y]) : ℝ) + 1) ^ e_d ≤ B) →
            (ys.map fun y ↦ ((X_i.length : ℝ) + 1) ^ α₀ * (([y].length : ℝ) + 1) ^ β₀ *
              ((OV.dim (X_i, [y]) : ℝ) + 1) ^ e_d).sum ≤ ys.length * B := by
          intro ys B hB
          induction ys with
          | nil => simp
          | cons y rest ih =>
            have hlen : ((y :: rest).length : ℝ) = (rest.length : ℝ) + 1 := by simp
            rw [List.map_cons, List.sum_cons, hlen]
            have h1 := hB y (by simp)
            have h2 := ih fun y' hy' ↦ hB y' (List.mem_cons_of_mem _ hy')
            have hdist : ((rest.length : ℝ) + 1) * B = (rest.length : ℝ) * B + B := by ring
            linarith only [h1, h2, hdist]
        simpa [Function.comp_def, mul_assoc] using hsum_le p.2 _ hterm
      have hreal : (tIdx (X_i, p.2.map fun y ↦ [y]) : ℝ) ≤ (tMax p : ℝ) := by
        refine (htIdx (X_i, p.2.map fun y ↦ [y])).trans ?_
        have hprep_le : ((encList encBits X_i).length + 1 : ℝ) ^ c ≤
            ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1) + 1) ^ c := by
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast Nat.add_le_add_right hXi_enc 1
        have henc_le : ((encPair (encList encBits) (encList (encList encBits))
              (X_i, p.2.map fun y ↦ [y])).length : ℝ) ≤
            2 * ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1)) + 1 +
              3 * ((encList encBits p.2).length : ℝ) := by exact_mod_cast hpair_enc
        dsimp only [tMax]
        push_cast
        have hc0 : (0 : ℝ) ≤ (cIdx : ℝ) := Nat.cast_nonneg cIdx
        have hsum_inner : (((encList encBits X_i).length : ℝ) + 1) ^ c +
              ((p.2.map fun y ↦ [y]).map fun Y ↦
                ((X_i.length : ℝ) + 1) ^ α₀ * ((Y.length : ℝ) + 1) ^ β₀ *
                  ((OV.dim (X_i, Y) : ℝ) + 1) ^ e_d).sum +
              ((encPair (encList encBits) (encList (encList encBits))
                (X_i, p.2.map fun y ↦ [y])).length : ℝ) ≤
            ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1) + 1) ^ c +
              (p.2.length : ℝ) * (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * (2 : ℝ) ^ β₀⌉₊ : ℝ) *
                ((OV.dim p : ℝ) + 1) ^ e_d +
              (2 * ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1)) + 1 +
                3 * ((encList encBits p.2).length : ℝ)) := by
          linarith only [hprep_le, hsum_q, henc_le]
        have hmul := mul_le_mul_of_nonneg_left hsum_inner hc0
        linarith only [hmul]
      exact_mod_cast hreal
    have hdec := computableInO_foldl_index hgIdx hqs hchunks htMax
    have hOV_spec : ∀ p : List (List Bool) × List (List Bool),
        p ∈ OV ↔ ((ovChunkList (ovChunkSize q p) p.1).any fun X_i ↦
          gIdx (X_i, p.2.map fun y ↦ [y])) = true := by
      intro p
      simp only [List.any_eq_true, ← hgIdx_spec, Set.mem_ofPred_eq, List.mem_map,
        exists_exists_and_eq_and, OV, List.mem_singleton]
      constructor
      · rintro ⟨a, ha, b, hb, horth⟩
        rw [← ovChunkList_flatten (ovChunkSize_pos q p) p.1, List.mem_flatten] at ha
        obtain ⟨X_i, hXi, haXi⟩ := ha
        exact ⟨X_i, hXi, b, hb, a, haXi, b, rfl, horth⟩
      · rintro ⟨X_i, hXi, b, hb, a, haXi, b', rfl, horth⟩
        have ha : a ∈ p.1 := by
          rw [← ovChunkList_flatten (ovChunkSize_pos q p) p.1, List.mem_flatten]
          exact ⟨X_i, hXi, haXi⟩
        exact ⟨a, ha, b', hb, horth⟩
    set ε₁ : ℝ := (1 - α₀) / (2 * q)
    have hε₁_pos : 0 < ε₁ := by positivity
    have hε₁_le : ε₁ ≤ 1 / 4 := by
      dsimp only [ε₁]
      have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast (by omega : 4 ≤ q)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hα₀_nn, hq4]
    have hε₁_le_q : ε₁ ≤ (1 : ℝ) / q := by
      dsimp only [ε₁]; rw [div_le_div_iff₀ (by positivity) hq_pos]; nlinarith only [hα₀_nn, hq_pos]
    have hε₁_le_aq : ε₁ ≤ (1 - α₀) / q := by
      dsimp only [ε₁]; rw [div_le_div_iff₀ (by positivity) hq_pos]; nlinarith only [hα₀_lt, hq_pos]
    set E : ℕ := max (D' + 2) (max (Dc + 2) (max (Ds + 2) (max (c + 2) (e_d + 2))))
    obtain ⟨Kchk, hKchk0, hchk_rle⟩ := ovChunkList_time_rle (q := q) (D' := D') (Dc := Dc)
      (E := E) hq1 (by omega) (by omega) (by omega) hε₁_le
    set C : ℝ := 13 + Kchk + 6 + 4 * (cIdx + 1) * ((3 : ℝ) ^ c + 3 * (2 ^ β₀ + 1) + 50)
    refine ⟨ε₁, hε₁_pos, E, decidableInTimeO_OV_of_shifted_bound hdec hOV_spec
      hε₁_pos (by linarith) (by positivity) (C := C) (e := E) fun p ↦ ?_⟩
    set M : ℝ := ((p.1.length + p.2.length + 1 : ℕ) : ℝ)
    set dR : ℝ := (OV.dim p : ℝ) + 1
    set gR : ℝ := (ovChunkSize q p : ℝ)
    have hM1 : 1 ≤ M := by
      dsimp only [M]; exact_mod_cast (by omega : 1 ≤ p.1.length + p.2.length + 1)
    have hM0 : 0 < M := by linarith
    have hd1 : 1 ≤ dR := by linarith [(Nat.cast_nonneg (OV.dim p) : (0 : ℝ) ≤ _)]
    have hg1 : 1 ≤ gR := by dsimp only [gR]; exact_mod_cast ovChunkSize_pos q p
    have hL : (((encOV p).length + 1 : ℕ) : ℝ) ≤ 6 * M * dR := length_encOV_add_one_rle p
    have hg_ub : gR ≤ M ^ ((1 : ℝ) / q) := ovChunkSize_rpow_le hq1 p
    have hts_ub : (((ovChunkList (ovChunkSize q p) p.1).length + 1 : ℕ) : ℝ) ≤
        4 * M ^ (1 - (1 : ℝ) / q) := ovChunkList_length_add_one_rle hq1 p
    have hM_mono : ∀ r : ℝ, r ≤ 2 - ε₁ → M ^ r ≤ M ^ (2 - ε₁) :=
      fun r hr ↦ Real.rpow_le_rpow_of_exponent_le hM1 hr
    have hd_mono : ∀ k : ℕ, k ≤ E → dR ^ k ≤ dR ^ E := fun k hk ↦ pow_le_pow_right₀ hd1 hk
    have hL_enc : ((encOV p).length : ℝ) ≤ 6 * M * dR := by
      have : ((encOV p).length : ℝ) ≤ (((encOV p).length + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith only [this, hL]
    have hYlen_le : ((p.2.length + 1 : ℕ) : ℝ) ≤ M := by
      dsimp only [M]; exact_mod_cast (by omega : p.2.length + 1 ≤ p.1.length + p.2.length + 1)
    have hYlen_le0 : (p.2.length : ℝ) ≤ M := by
      dsimp only [M]; exact_mod_cast (by omega : p.2.length ≤ p.1.length + p.2.length + 1)
    have hL2_le : ((encList encBits p.2).length : ℝ) ≤ 6 * M * dR := by
      have h := length_le_encPair_right (encList encBits) (encList encBits) p
      have : ((encList encBits p.2).length : ℝ) ≤ ((encOV p).length : ℝ) := by exact_mod_cast h
      linarith only [this, hL_enc]
    have hd2_le : ((listMax List.length p.2 + 1 : ℕ) : ℝ) ≤ dR := by
      have : listMax List.length p.2 ≤ OV.dim p := by
        simp only [OV.dim, listMax_append_eq]; exact le_max_right _ _
      dsimp only [dR]; exact_mod_cast Nat.add_le_add_right this 1
    have hL_tot : ((encOV p).length : ℝ) ≤ 6 * (M ^ (2 - ε₁) * dR ^ E) := by
      have hM_1 : M ≤ M ^ (2 - ε₁) := by simpa [Real.rpow_one] using hM_mono 1 (by linarith)
      have hd_1 : dR ≤ dR ^ E := by simpa using hd_mono 1 (by omega)
      have hmul := mul_le_mul hM_1 hd_1 (by positivity) (by positivity)
      linarith only [hL_enc, hmul]
    have hT1 : (((encOV p).length + ((encList encBits p.2).length +
        (p.2.length + 1) * (listMax List.length p.2 + 1) ^ Ds) : ℕ) : ℝ) ≤
        13 * (M ^ (2 - ε₁) * dR ^ E) := by
      have hM_1 : M ≤ M ^ (2 - ε₁) := by simpa [Real.rpow_one] using hM_mono 1 (by linarith)
      have hd_1 : dR ≤ dR ^ E := by simpa using hd_mono 1 (by omega)
      have hd_Ds : ((listMax List.length p.2 + 1 : ℕ) : ℝ) ^ Ds ≤ dR ^ E :=
        (pow_le_pow_left₀ (by positivity) hd2_le Ds).trans (hd_mono Ds (by omega))
      push_cast
      have hmul1 : ((p.2.length : ℝ) + 1) * ((listMax List.length p.2 : ℝ) + 1) ^ Ds ≤
          M ^ (2 - ε₁) * dR ^ E := by
        have hY' : (p.2.length : ℝ) + 1 ≤ M ^ (2 - ε₁) := by
          have : (p.2.length : ℝ) + 1 ≤ M := by simpa using hYlen_le
          linarith only [this, hM_1]
        exact mul_le_mul hY' (by simpa using hd_Ds) (by positivity) (by positivity)
      have hmul2 : 6 * M * dR ≤ 6 * (M ^ (2 - ε₁) * dR ^ E) := by
        have := mul_le_mul hM_1 hd_1 (by positivity) (by positivity); linarith only [this]
      linarith only [hL_tot, hL2_le, hmul1, hmul2]
    have hT2 := hchk_rle p
    have hT3 : (((ovChunkList (ovChunkSize q p) p.1).length + 1 : ℕ) : ℝ) *
        ((tMax p + (encList (encList encBits) (p.2.map fun y ↦ [y])).length +
          (encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length + 1 : ℕ) : ℝ) ≤
        4 * (cIdx + 1) * ((3 : ℝ) ^ c + 3 * (2 ^ β₀ + 1) + 50) * (M ^ (2 - ε₁) * dR ^ E) := by
      have hPA : ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1) + 1) ^ c ≤
          (3 : ℝ) ^ c * M ^ ((c : ℝ) / q) * dR ^ c := by
        have hbase : ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1) + 1) ≤ 3 * gR * dR := by
          have : 1 ≤ gR * dR := one_le_mul_of_one_le_of_one_le hg1 hd1
          dsimp only [gR, dR]; nlinarith only [this, hg1, hd1]
        calc ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1) + 1) ^ c
            ≤ (3 * gR * dR) ^ c := pow_le_pow_left₀ (by positivity) hbase c
          _ = (3 : ℝ) ^ c * gR ^ c * dR ^ c := by rw [mul_pow, mul_pow]
          _ ≤ (3 : ℝ) ^ c * (M ^ ((1 : ℝ) / q)) ^ c * dR ^ c := by gcongr
          _ = (3 : ℝ) ^ c * M ^ ((c : ℝ) / q) * dR ^ c := by
              rw [← Real.rpow_natCast (M ^ ((1 : ℝ) / q)) c, ← Real.rpow_mul hM0.le]
              have hdiv : (1 : ℝ) / q * (c : ℝ) = (c : ℝ) / q := by ring
              rw [hdiv]
      have hc_q : (c : ℝ) / q ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hq_pos (by norm_num)]
        have hnat : c * 4 ≤ 1 * q := by omega
        exact_mod_cast hnat
      have hPA_tot : M ^ (1 - (1 : ℝ) / q) *
            ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1) + 1) ^ c ≤
          (3 : ℝ) ^ c * (M ^ (2 - ε₁) * dR ^ E) := by
        have hM_c : M ^ (1 - (1 : ℝ) / q) * M ^ ((c : ℝ) / q) ≤ M ^ (2 - ε₁) := by
          rw [← Real.rpow_add hM0]
          exact hM_mono _ (by linarith only [hc_q, hε₁_le, div_nonneg zero_le_one hq_pos.le])
        calc _ ≤ M ^ (1 - (1 : ℝ) / q) * ((3 : ℝ) ^ c * M ^ ((c : ℝ) / q) * dR ^ c) := by gcongr
          _ = (3 : ℝ) ^ c * ((M ^ (1 - (1 : ℝ) / q) * M ^ ((c : ℝ) / q)) * dR ^ c) := by ring
          _ ≤ (3 : ℝ) ^ c * (M ^ (2 - ε₁) * dR ^ E) := by gcongr; omega
      have hceil_ub : (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * (2 : ℝ) ^ β₀⌉₊ : ℝ) ≤
          3 * (2 ^ β₀ + 1) * M ^ (α₀ / q) := by
        have hlt : (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * (2 : ℝ) ^ β₀⌉₊ : ℝ) ≤
            ((ovChunkSize q p : ℝ) + 1) ^ α₀ * (2 : ℝ) ^ β₀ + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hg_a : ((ovChunkSize q p : ℝ) + 1) ^ α₀ ≤ 2 * M ^ (α₀ / q) := by
          calc ((ovChunkSize q p : ℝ) + 1) ^ α₀ ≤ (2 * gR) ^ α₀ :=
                Real.rpow_le_rpow (by positivity) (by dsimp only [gR]; linarith only [hg1]) hα₀_nn
            _ = (2 : ℝ) ^ α₀ * gR ^ α₀ := Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ (2 : ℝ) ^ (1 : ℝ) * (M ^ ((1 : ℝ) / q)) ^ α₀ :=
                mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₀_lt.le)
                  (Real.rpow_le_rpow (by positivity) hg_ub hα₀_nn) (by positivity) (by positivity)
            _ = 2 * M ^ (α₀ / q) := by
                rw [Real.rpow_one, ← Real.rpow_mul hM0.le]
                have hdiv : (1 : ℝ) / q * α₀ = α₀ / q := by ring
                rw [hdiv]
        have hMa1 : 1 ≤ M ^ (α₀ / q) := Real.one_le_rpow hM1 (by positivity)
        have h2b0 : (0 : ℝ) ≤ (2 : ℝ) ^ β₀ := by positivity
        nlinarith only [hlt, hg_a, hMa1, h2b0]
      have hPB_tot : M ^ (1 - (1 : ℝ) / q) * ((p.2.length : ℝ) *
            (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * (2 : ℝ) ^ β₀⌉₊ : ℝ) * dR ^ e_d) ≤
          3 * (2 ^ β₀ + 1) * (M ^ (2 - ε₁) * dR ^ E) := by
        have hM_a : M ^ (1 - (1 : ℝ) / q) * M * M ^ (α₀ / q) ≤ M ^ (2 - ε₁) := by
          calc M ^ (1 - (1 : ℝ) / q) * M * M ^ (α₀ / q)
              = M ^ (1 - (1 : ℝ) / q) * M ^ (1 : ℝ) * M ^ (α₀ / q) := by rw [Real.rpow_one]
            _ = M ^ ((1 - (1 : ℝ) / q) + 1 + α₀ / q) := by
                rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]
            _ = M ^ (2 - (1 - α₀) / q) := by congr 1; ring
            _ ≤ M ^ (2 - ε₁) := hM_mono _ (by linarith only [hε₁_le_aq])
        calc _ ≤ M ^ (1 - (1 : ℝ) / q) * (M * (3 * (2 ^ β₀ + 1) * M ^ (α₀ / q)) * dR ^ e_d) := by
              gcongr
          _ = 3 * (2 ^ β₀ + 1) * ((M ^ (1 - (1 : ℝ) / q) * M * M ^ (α₀ / q)) * dR ^ e_d) := by ring
          _ ≤ 3 * (2 ^ β₀ + 1) * (M ^ (2 - ε₁) * dR ^ E) := by gcongr; omega
      have hqs_enc_le : ((encList (encList encBits) (p.2.map fun y ↦ [y])).length : ℝ) ≤
          18 * M * dR := by
        have h1' : ((encList (encList encBits) (p.2.map fun y ↦ [y])).length : ℝ) ≤
            3 * ((encList encBits p.2).length : ℝ) := by
          exact_mod_cast length_encList_mapSingleton_le p.2
        linarith only [h1', hL2_le]
      have hts_enc_le :
          ((encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length : ℝ) ≤
          18 * M * dR := by
        have h1 := length_encList_ovChunkList_le (ovChunkSize_pos q p) p.1
        have h2 := length_le_encPair_left (encList encBits) (encList encBits) p
        have h3 : ((encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length : ℝ) ≤
            3 * ((encOV p).length : ℝ) := by exact_mod_cast (h1.trans (Nat.mul_le_mul_left 3 h2))
        linarith only [h3, hL_enc]
      have hg_le_M : gR ≤ M := by
        calc gR ≤ M ^ ((1 : ℝ) / q) := hg_ub
          _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1
              (by rw [div_le_one hq_pos]; exact_mod_cast hq1)
          _ = M := Real.rpow_one M
      have hPC_tot : M ^ (1 - (1 : ℝ) / q) * (M * dR) ≤ M ^ (2 - ε₁) * dR ^ E := by
        have hM_q : M ^ (1 - (1 : ℝ) / q) * M ≤ M ^ (2 - ε₁) := by
          calc M ^ (1 - (1 : ℝ) / q) * M = M ^ (1 - (1 : ℝ) / q) * M ^ (1 : ℝ) := by
                rw [Real.rpow_one]
            _ = M ^ (2 - (1 : ℝ) / q) := by rw [← Real.rpow_add hM0]; congr 1; ring
            _ ≤ M ^ (2 - ε₁) := hM_mono _ (by linarith only [hε₁_le_q])
        have hd_1 : dR ≤ dR ^ E := by simpa using hd_mono 1 (by omega)
        calc M ^ (1 - (1 : ℝ) / q) * (M * dR) = (M ^ (1 - (1 : ℝ) / q) * M) * dR := by ring
          _ ≤ M ^ (2 - ε₁) * dR ^ E := mul_le_mul hM_q hd_1 (by positivity) (by positivity)
      have h1_tot : M ^ (1 - (1 : ℝ) / q) ≤ M ^ (2 - ε₁) * dR ^ E := by
        have : M ^ (1 - (1 : ℝ) / q) ≤ M ^ (1 - (1 : ℝ) / q) * (M * dR) :=
          le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hM1 hd1)
        linarith only [this, hPC_tot]
      have hinside : M ^ (1 - (1 : ℝ) / q) *
          ((tMax p + (encList (encList encBits) (p.2.map fun y ↦ [y])).length +
            (encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length + 1 : ℕ) : ℝ) ≤
          (cIdx + 1) * ((3 : ℝ) ^ c + 3 * (2 ^ β₀ + 1) + 50) * (M ^ (2 - ε₁) * dR ^ E) := by
        have hMd1 : 1 ≤ M * dR := one_le_mul_of_one_le_of_one_le hM1 hd1
        have hgd : gR * (2 * (OV.dim p : ℝ) + 1) ≤ 2 * (M * dR) := by
          have h1 : 2 * (OV.dim p : ℝ) + 1 ≤ 2 * dR := by dsimp only [dR]; linarith
          have h2 := mul_le_mul hg_le_M h1 (by positivity) (by positivity)
          linarith only [h2]
        have hlin : (2 * ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1)) + 1 +
            3 * ((encList encBits p.2).length : ℝ)) ≤ 24 * (M * dR) := by
          dsimp only [gR] at hgd; linarith only [hMd1, hgd, hL2_le]
        have hMq0 : (0 : ℝ) ≤ M ^ (1 - (1 : ℝ) / q) := by positivity
        have hc0 : (0 : ℝ) ≤ (cIdx : ℝ) := Nat.cast_nonneg cIdx
        have hL' : M ^ (1 - (1 : ℝ) / q) *
            (2 * ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1)) + 1 +
              3 * ((encList encBits p.2).length : ℝ)) ≤ 24 * (M ^ (2 - ε₁) * dR ^ E) := by
          have := mul_le_mul_of_nonneg_left hlin hMq0
          linarith only [this, hPC_tot]
        have hRest : M ^ (1 - (1 : ℝ) / q) *
            (((encList (encList encBits) (p.2.map fun y ↦ [y])).length : ℝ) +
              ((encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length : ℝ) + 1) ≤
            37 * (M ^ (2 - ε₁) * dR ^ E) := by
          have hsum : ((encList (encList encBits) (p.2.map fun y ↦ [y])).length : ℝ) +
              ((encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length : ℝ) + 1 ≤
              37 * (M * dR) := by linarith only [hMd1, hqs_enc_le, hts_enc_le]
          have := mul_le_mul_of_nonneg_left hsum hMq0
          linarith only [this, hPC_tot]
        set X := M ^ (2 - ε₁) * dR ^ E
        have hX0 : 0 ≤ X := by positivity
        have h3c0 : (0 : ℝ) ≤ (3 : ℝ) ^ c := by positivity
        have h2b0 : (0 : ℝ) ≤ (2 : ℝ) ^ β₀ + 1 := by positivity
        have h1m := mul_le_mul_of_nonneg_left hPA_tot hc0
        have h2m := mul_le_mul_of_nonneg_left hPB_tot hc0
        have h3m := mul_le_mul_of_nonneg_left hL' hc0
        have h4m := mul_le_mul_of_nonneg_left h1_tot hc0
        dsimp only [tMax]
        push_cast
        dsimp only [dR, X] at h1m h2m h3m h4m hRest hX0 h3c0 h2b0 ⊢
        nlinarith only [h1m, h2m, h3m, h4m, hRest, hX0, h3c0, h2b0, hc0]
      calc _ ≤ (4 * M ^ (1 - (1 : ℝ) / q)) *
            ((tMax p + (encList (encList encBits) (p.2.map fun y ↦ [y])).length +
              (encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length +
                1 : ℕ) : ℝ) := by
            gcongr
        _ = 4 * (M ^ (1 - (1 : ℝ) / q) *
            ((tMax p + (encList (encList encBits) (p.2.map fun y ↦ [y])).length +
              (encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length +
                1 : ℕ) : ℝ)) := by
            ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hinside (by norm_num)).trans_eq (by ring)
    have hC0 : 0 ≤ C := by positivity
    have hC_eq : C * (M ^ (2 - ε₁) * dR ^ E) =
        13 * (M ^ (2 - ε₁) * dR ^ E) + Kchk * (M ^ (2 - ε₁) * dR ^ E) +
        6 * (M ^ (2 - ε₁) * dR ^ E) +
        4 * (cIdx + 1) * ((3 : ℝ) ^ c + 3 * (2 ^ β₀ + 1) + 50) * (M ^ (2 - ε₁) * dR ^ E) := by
      dsimp only [C]; ring
    rw [show ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ (2 - ε₁) * ((OV.dim p : ℝ) + 1) ^ E =
        M ^ (2 - ε₁) * dR ^ E from rfl, hC_eq]
    dsimp only [M, dR] at hT1 hT2 hT3 hL_tot ⊢
    push_cast at hT1 hT2 hT3 hL_tot ⊢
    linarith only [hT1, hT2, hT3, hL_tot, hC0]
  · -- Case 2: `β₀ < 1`. Partition `X` into chunks of size `g`, issue single query `[p.2]`.
    have hβ₀_lt : β₀ < 1 := max_lt hβ_lt one_pos
    set A : ℕ := ⌈α₀⌉₊ + 1
    have hA_ge : α₀ ≤ (A : ℝ) := by
      have := Nat.le_ceil α₀; push_cast [A]; linarith
    set q : ℕ := max (4 * (A + c + Dc + 2)) (⌈4 * (A : ℝ) / (1 - β₀)⌉₊ + 2)
    have hq1 : 1 ≤ q := by omega
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hAq : (A : ℝ) / q ≤ (1 - β₀) / 4 := by
      have hq_ge : 4 * (A : ℝ) / (1 - β₀) ≤ (q : ℝ) := by
        have h1 := Nat.le_ceil (4 * (A : ℝ) / (1 - β₀))
        have h2_nat : ⌈4 * (A : ℝ) / (1 - β₀)⌉₊ ≤ q :=
          (Nat.le_add_right _ 2).trans (le_max_right (4 * (A + c + Dc + 2)) _)
        have h2 : (⌈4 * (A : ℝ) / (1 - β₀)⌉₊ : ℝ) ≤ q := by exact_mod_cast h2_nat
        linarith
      rw [div_le_div_iff₀ hq_pos (by norm_num)]
      have h1b : 0 < 1 - β₀ := by linarith
      have := (div_le_iff₀ h1b).mp hq_ge
      nlinarith only [this]
    obtain ⟨D', hchunks⟩ := hchunk_all q hq1
    have hqs : ComputableInO (fun p : List (List Bool) × List (List Bool) ↦ [p.2])
        encOV (encList (encList encBits))
        (fun p ↦ (encOV p).length) (fun p ↦ (encOV p).length) := by
      have hcons := ComputableInO.of_linear (ComputableInDegree.cons (encList encBits))
      have hpair := (ComputableInO.snd (encList encBits) (encList encBits)).prod
        (ComputableInO.constZero (encIn := encOV) (encMid := encList (encList encBits))
          ([] : List (List (List Bool))))
      exact (hcons.comp_linear hpair).mono 2
        (fun _ ↦ by dsimp only [encOV]; omega) (fun _ ↦ by dsimp only [encOV]; omega)
    set tMax : List (List Bool) × List (List Bool) → ℕ := fun p ↦
      cIdx * (((ovChunkSize q p * (2 * OV.dim p + 1) + 1) ^ c) +
        ⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * ((p.2.length : ℝ) + 1) ^ β₀⌉₊ *
          (OV.dim p + 1) ^ e_d +
        (2 * (ovChunkSize q p * (2 * OV.dim p + 1)) + 1 + 2 * (encList encBits p.2).length + 1)) +
      cIdx
    have htMax : ∀ p X_i, X_i ∈ ovChunkList (ovChunkSize q p) p.1 →
        tIdx (X_i, [p.2]) ≤ tMax p := by
      intro p X_i hXi
      have hXi_len := (ovChunkList_mem_length_le (ovChunkSize_pos q p) p.1 hXi).2
      have hXi_sub : ∀ v ∈ X_i, v ∈ p.1 := by
        intro v hv
        rw [← ovChunkList_flatten (ovChunkSize_pos q p) p.1, List.mem_flatten]
        exact ⟨X_i, hXi, hv⟩
      have hXi_enc : (encList encBits X_i).length ≤ ovChunkSize q p * (2 * OV.dim p + 1) := by
        refine (length_encList_bits_le_of_forall_le fun v hv ↦ ?_).trans
          (Nat.mul_le_mul_right _ hXi_len)
        exact le_listMax (f := List.length) (List.mem_append_left p.2 (hXi_sub v hv))
      have hpair_enc : (encPair (encList encBits) (encList (encList encBits)) (X_i, [p.2])).length ≤
          2 * (ovChunkSize q p * (2 * OV.dim p + 1)) + 1 + 2 * (encList encBits p.2).length +
            1 := by
        rw [length_encPair, encList_cons, encList_nil, List.append_nil, length_frame]
        dsimp only; omega
      have hdim_le : OV.dim (X_i, p.2) ≤ OV.dim p := by
        simp only [OV.dim]
        refine listMax_le_of_forall fun v hv ↦ ?_
        simp only [List.mem_append] at hv
        rcases hv with hv | hv
        · exact le_listMax (f := List.length) (List.mem_append_left p.2 (hXi_sub v hv))
        · exact le_listMax (f := List.length) (List.mem_append_right p.1 hv)
      have hq_term : ((X_i.length : ℝ) + 1) ^ α₀ * ((p.2.length : ℝ) + 1) ^ β₀ *
            ((OV.dim (X_i, p.2) : ℝ) + 1) ^ e_d ≤
          (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * ((p.2.length : ℝ) + 1) ^ β₀⌉₊ : ℝ) *
            ((OV.dim p : ℝ) + 1) ^ e_d := by
        have hXle : ((X_i.length : ℝ) + 1) ^ α₀ ≤ ((ovChunkSize q p : ℝ) + 1) ^ α₀ := by
          apply Real.rpow_le_rpow (by positivity) _ hα₀_nn
          exact_mod_cast Nat.add_le_add_right hXi_len 1
        have h1 : ((X_i.length : ℝ) + 1) ^ α₀ * ((p.2.length : ℝ) + 1) ^ β₀ ≤
            (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * ((p.2.length : ℝ) + 1) ^ β₀⌉₊ : ℝ) :=
          (mul_le_mul_of_nonneg_right hXle (by positivity)).trans (Nat.le_ceil _)
        have h2 : ((OV.dim (X_i, p.2) : ℝ) + 1) ^ e_d ≤ ((OV.dim p : ℝ) + 1) ^ e_d := by gcongr
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hreal : (tIdx (X_i, [p.2]) : ℝ) ≤ (tMax p : ℝ) := by
        refine (htIdx (X_i, [p.2])).trans ?_
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hprep_le : ((encList encBits X_i).length + 1 : ℝ) ^ c ≤
            ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1) + 1) ^ c := by
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast Nat.add_le_add_right hXi_enc 1
        have henc_le : ((encPair (encList encBits) (encList (encList encBits)) (X_i,
          [p.2])).length : ℝ) ≤
            2 * ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1)) + 1 +
              2 * ((encList encBits p.2).length : ℝ) + 1 := by exact_mod_cast hpair_enc
        dsimp only [tMax]
        push_cast
        have hc0 : (0 : ℝ) ≤ (cIdx : ℝ) := Nat.cast_nonneg cIdx
        have hsum_inner : (((encList encBits X_i).length : ℝ) + 1) ^ c +
              ((X_i.length : ℝ) + 1) ^ α₀ * ((p.2.length : ℝ) + 1) ^ β₀ *
                ((OV.dim (X_i, p.2) : ℝ) + 1) ^ e_d +
              ((encPair (encList encBits) (encList (encList encBits)) (X_i, [p.2])).length : ℝ) ≤
            ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1) + 1) ^ c +
              (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * ((p.2.length : ℝ) + 1) ^ β₀⌉₊ : ℝ) *
                ((OV.dim p : ℝ) + 1) ^ e_d +
              (2 * ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1)) + 1 +
                2 * ((encList encBits p.2).length : ℝ) + 1) := by
          linarith only [hprep_le, hq_term, henc_le]
        have hmul := mul_le_mul_of_nonneg_left hsum_inner hc0
        linarith only [hmul]
      exact_mod_cast hreal
    have hdec := computableInO_foldl_index hgIdx hqs hchunks htMax
    have hOV_spec : ∀ p : List (List Bool) × List (List Bool),
        p ∈ OV ↔ ((ovChunkList (ovChunkSize q p) p.1).any fun X_i ↦ gIdx (X_i, [p.2])) = true := by
      intro p
      simp only [List.any_eq_true, ← hgIdx_spec, Set.mem_ofPred_eq, List.mem_singleton,
        exists_eq_left, OV]
      constructor
      · rintro ⟨a, ha, b, hb, horth⟩
        rw [← ovChunkList_flatten (ovChunkSize_pos q p) p.1, List.mem_flatten] at ha
        obtain ⟨X_i, hXi, haXi⟩ := ha
        exact ⟨X_i, hXi, a, haXi, b, hb, horth⟩
      · rintro ⟨X_i, hXi, a, haXi, b, hb, horth⟩
        have ha : a ∈ p.1 := by
          rw [← ovChunkList_flatten (ovChunkSize_pos q p) p.1, List.mem_flatten]
          exact ⟨X_i, hXi, haXi⟩
        exact ⟨a, ha, b, hb, horth⟩
    set ε₁ : ℝ := min ((1 - β₀) / 4) ((1 : ℝ) / (2 * q))
    have hε₁_pos : 0 < ε₁ := lt_min (by linarith) (by positivity)
    have hε₁_le : ε₁ ≤ 1 / 4 := by
      refine (min_le_right _ _).trans ?_
      have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast (by omega : 4 ≤ q)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hq4]
    have hε₁_le_q : ε₁ ≤ (1 : ℝ) / q := by
      refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by positivity) hq_pos]; nlinarith only [hq_pos]
    have hε₁_le_b : ε₁ ≤ (1 - β₀) / 4 := min_le_left _ _
    set E : ℕ := max (D' + 2) (max (Dc + 2) (max (c + 2) (e_d + 2)))
    obtain ⟨Kchk, hKchk0, hchk_rle⟩ := ovChunkList_time_rle (q := q) (D' := D') (Dc := Dc)
      (E := E) hq1 (by omega) (by omega) (by omega) hε₁_le
    set C : ℝ := 12 + Kchk + 4 * (cIdx + 1) * ((3 : ℝ) ^ c + (2 : ℝ) ^ A + 55)
    refine ⟨ε₁, hε₁_pos, E, decidableInTimeO_OV_of_shifted_bound hdec hOV_spec
      hε₁_pos (by linarith) (by positivity) (C := C) (e := E) fun p ↦ ?_⟩
    set M : ℝ := ((p.1.length + p.2.length + 1 : ℕ) : ℝ)
    set dR : ℝ := (OV.dim p : ℝ) + 1
    set gR : ℝ := (ovChunkSize q p : ℝ)
    have hM1 : 1 ≤ M := by
      dsimp only [M]; exact_mod_cast (by omega : 1 ≤ p.1.length + p.2.length + 1)
    have hM0 : 0 < M := by linarith
    have hd1 : 1 ≤ dR := by linarith [(Nat.cast_nonneg (OV.dim p) : (0 : ℝ) ≤ _)]
    have hg1 : 1 ≤ gR := by dsimp only [gR]; exact_mod_cast ovChunkSize_pos q p
    have hL : (((encOV p).length + 1 : ℕ) : ℝ) ≤ 6 * M * dR := length_encOV_add_one_rle p
    have hg_ub : gR ≤ M ^ ((1 : ℝ) / q) := ovChunkSize_rpow_le hq1 p
    have hts_ub : (((ovChunkList (ovChunkSize q p) p.1).length + 1 : ℕ) : ℝ) ≤
        4 * M ^ (1 - (1 : ℝ) / q) := ovChunkList_length_add_one_rle hq1 p
    have hM_mono : ∀ r : ℝ, r ≤ 2 - ε₁ → M ^ r ≤ M ^ (2 - ε₁) :=
      fun r hr ↦ Real.rpow_le_rpow_of_exponent_le hM1 hr
    have hd_mono : ∀ k : ℕ, k ≤ E → dR ^ k ≤ dR ^ E := fun k hk ↦ pow_le_pow_right₀ hd1 hk
    have hL_enc : ((encOV p).length : ℝ) ≤ 6 * M * dR := by
      have : ((encOV p).length : ℝ) ≤ (((encOV p).length + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith only [this, hL]
    have hL2_le : ((encList encBits p.2).length : ℝ) ≤ 6 * M * dR := by
      have h := length_le_encPair_right (encList encBits) (encList encBits) p
      have : ((encList encBits p.2).length : ℝ) ≤ ((encOV p).length : ℝ) := by exact_mod_cast h
      linarith only [this, hL_enc]
    have hYlen_le : ((p.2.length : ℝ) + 1) ≤ M := by
      dsimp only [M]
      have : p.2.length + 1 ≤ p.1.length + p.2.length + 1 := by omega
      exact_mod_cast this
    have hT2 := hchk_rle p
    have hL_tot : ((encOV p).length : ℝ) ≤ 6 * (M ^ (2 - ε₁) * dR ^ E) := by
      have hM_1 : M ≤ M ^ (2 - ε₁) := by simpa [Real.rpow_one] using hM_mono 1 (by linarith)
      have hd_1 : dR ≤ dR ^ E := by simpa using hd_mono 1 (by omega)
      have hmul := mul_le_mul hM_1 hd_1 (by positivity) (by positivity)
      linarith only [hL_enc, hmul]
    have hT3 : (((ovChunkList (ovChunkSize q p) p.1).length + 1 : ℕ) : ℝ) *
        ((tMax p + (encList (encList encBits) [p.2]).length +
          (encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length + 1 : ℕ) : ℝ) ≤
        4 * (cIdx + 1) * ((3 : ℝ) ^ c + (2 : ℝ) ^ A + 55) * (M ^ (2 - ε₁) * dR ^ E) := by
      have hc_q : (c : ℝ) / q ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hq_pos (by norm_num)]
        have hnat : c * 4 ≤ 1 * q := by omega
        exact_mod_cast hnat
      have hPA_tot : M ^ (1 - (1 : ℝ) / q) *
            ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1) + 1) ^ c ≤
          (3 : ℝ) ^ c * (M ^ (2 - ε₁) * dR ^ E) := by
        have hbase : ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1) + 1) ≤ 3 * gR * dR := by
          have : 1 ≤ gR * dR := one_le_mul_of_one_le_of_one_le hg1 hd1
          dsimp only [gR, dR]; nlinarith only [this, hg1, hd1]
        have hPA : ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1) + 1) ^ c ≤
            (3 : ℝ) ^ c * M ^ ((c : ℝ) / q) * dR ^ c := by
          calc _ ≤ (3 * gR * dR) ^ c := pow_le_pow_left₀ (by positivity) hbase c
            _ = (3 : ℝ) ^ c * gR ^ c * dR ^ c := by rw [mul_pow, mul_pow]
            _ ≤ (3 : ℝ) ^ c * (M ^ ((1 : ℝ) / q)) ^ c * dR ^ c := by gcongr
            _ = (3 : ℝ) ^ c * M ^ ((c : ℝ) / q) * dR ^ c := by
                rw [← Real.rpow_natCast (M ^ ((1 : ℝ) / q)) c, ← Real.rpow_mul hM0.le]
                have hdiv : (1 : ℝ) / q * (c : ℝ) = (c : ℝ) / q := by ring
                rw [hdiv]
        have hM_c : M ^ (1 - (1 : ℝ) / q) * M ^ ((c : ℝ) / q) ≤ M ^ (2 - ε₁) := by
          rw [← Real.rpow_add hM0]
          exact hM_mono _ (by linarith only [hc_q, hε₁_le, div_nonneg zero_le_one hq_pos.le])
        calc _ ≤ M ^ (1 - (1 : ℝ) / q) * ((3 : ℝ) ^ c * M ^ ((c : ℝ) / q) * dR ^ c) := by gcongr
          _ = (3 : ℝ) ^ c * ((M ^ (1 - (1 : ℝ) / q) * M ^ ((c : ℝ) / q)) * dR ^ c) := by ring
          _ ≤ (3 : ℝ) ^ c * (M ^ (2 - ε₁) * dR ^ E) := by gcongr; omega
      have hceil_ub : (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * ((p.2.length : ℝ) + 1) ^ β₀⌉₊ : ℝ) ≤
          (2 : ℝ) ^ A * M ^ ((A : ℝ) / q + β₀) + 1 := by
        have hlt : (⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * ((p.2.length : ℝ) + 1) ^ β₀⌉₊ : ℝ) ≤
            ((ovChunkSize q p : ℝ) + 1) ^ α₀ * ((p.2.length : ℝ) + 1) ^ β₀ + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hg_a : ((ovChunkSize q p : ℝ) + 1) ^ α₀ ≤ (2 : ℝ) ^ A * M ^ ((A : ℝ) / q) := by
          have h2g1 : 1 ≤ 2 * gR := by linarith only [hg1]
          calc ((ovChunkSize q p : ℝ) + 1) ^ α₀ ≤ (2 * gR) ^ α₀ :=
                Real.rpow_le_rpow (by positivity) (by dsimp only [gR]; linarith only [hg1]) hα₀_nn
            _ ≤ (2 * gR) ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le h2g1 hA_ge
            _ = (2 : ℝ) ^ (A : ℝ) * gR ^ (A : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ (2 : ℝ) ^ A * (M ^ ((1 : ℝ) / q)) ^ (A : ℝ) := by
                rw [Real.rpow_natCast]
                exact mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity) hg_ub (Nat.cast_nonneg A)) (by positivity)
            _ = (2 : ℝ) ^ A * M ^ ((A : ℝ) / q) := by
                rw [← Real.rpow_mul hM0.le]; congr 2; ring
        have hYb : ((p.2.length : ℝ) + 1) ^ β₀ ≤ M ^ β₀ :=
          Real.rpow_le_rpow (by positivity) hYlen_le hβ₀_nn
        have hmul : ((ovChunkSize q p : ℝ) + 1) ^ α₀ * ((p.2.length : ℝ) + 1) ^ β₀ ≤
            (2 : ℝ) ^ A * M ^ ((A : ℝ) / q + β₀) := by
          calc _ ≤ ((2 : ℝ) ^ A * M ^ ((A : ℝ) / q)) * M ^ β₀ :=
                mul_le_mul hg_a hYb (by positivity) (by positivity)
            _ = (2 : ℝ) ^ A * (M ^ ((A : ℝ) / q) * M ^ β₀) := by ring
            _ = (2 : ℝ) ^ A * M ^ ((A : ℝ) / q + β₀) := by rw [← Real.rpow_add hM0]
        linarith only [hlt, hmul]
      have hPB_tot : M ^ (1 - (1 : ℝ) / q) *
            ((⌈((ovChunkSize q p : ℝ) + 1) ^ α₀ * ((p.2.length : ℝ) + 1) ^ β₀⌉₊ : ℝ) *
              dR ^ e_d) ≤ ((2 : ℝ) ^ A + 1) * (M ^ (2 - ε₁) * dR ^ E) := by
        have hM_ab : M ^ (1 - (1 : ℝ) / q) * M ^ ((A : ℝ) / q + β₀) ≤ M ^ (2 - ε₁) := by
          rw [← Real.rpow_add hM0]
          exact hM_mono _
            (by linarith only [hAq, hε₁_le_b, hβ₀_lt, div_nonneg zero_le_one hq_pos.le])
        have hM_1q : M ^ (1 - (1 : ℝ) / q) ≤ M ^ (2 - ε₁) :=
          hM_mono _ (by linarith only [hε₁_le, div_nonneg zero_le_one hq_pos.le])
        have hd_e : dR ^ e_d ≤ dR ^ E := hd_mono e_d (by omega)
        calc _ ≤ M ^ (1 - (1 : ℝ) / q) *
              (((2 : ℝ) ^ A * M ^ ((A : ℝ) / q + β₀) + 1) * dR ^ e_d) := by gcongr
          _ = ((2 : ℝ) ^ A * (M ^ (1 - (1 : ℝ) / q) * M ^ ((A : ℝ) / q + β₀)) +
              M ^ (1 - (1 : ℝ) / q)) * dR ^ e_d := by ring
          _ ≤ ((2 : ℝ) ^ A * M ^ (2 - ε₁) + M ^ (2 - ε₁)) * dR ^ E := by gcongr
          _ = ((2 : ℝ) ^ A + 1) * (M ^ (2 - ε₁) * dR ^ E) := by ring
      have hg_le_M : gR ≤ M := by
        calc gR ≤ M ^ ((1 : ℝ) / q) := hg_ub
          _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1
              (by rw [div_le_one hq_pos]; exact_mod_cast hq1)
          _ = M := Real.rpow_one M
      have hPC_tot : M ^ (1 - (1 : ℝ) / q) * (M * dR) ≤ M ^ (2 - ε₁) * dR ^ E := by
        have hM_q : M ^ (1 - (1 : ℝ) / q) * M ≤ M ^ (2 - ε₁) := by
          calc M ^ (1 - (1 : ℝ) / q) * M = M ^ (1 - (1 : ℝ) / q) * M ^ (1 : ℝ) := by
                rw [Real.rpow_one]
            _ = M ^ (2 - (1 : ℝ) / q) := by rw [← Real.rpow_add hM0]; congr 1; ring
            _ ≤ M ^ (2 - ε₁) := hM_mono _ (by linarith only [hε₁_le_q])
        have hd_1 : dR ≤ dR ^ E := by simpa using hd_mono 1 (by omega)
        calc M ^ (1 - (1 : ℝ) / q) * (M * dR) = (M ^ (1 - (1 : ℝ) / q) * M) * dR := by ring
          _ ≤ M ^ (2 - ε₁) * dR ^ E := mul_le_mul hM_q hd_1 (by positivity) (by positivity)
      have h1_tot : M ^ (1 - (1 : ℝ) / q) ≤ M ^ (2 - ε₁) * dR ^ E := by
        have : M ^ (1 - (1 : ℝ) / q) ≤ M ^ (1 - (1 : ℝ) / q) * (M * dR) :=
          le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hM1 hd1)
        linarith only [this, hPC_tot]
      have hts_enc_le :
          ((encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length : ℝ) ≤
          18 * M * dR := by
        have h1 := length_encList_ovChunkList_le (ovChunkSize_pos q p) p.1
        have h2 := length_le_encPair_left (encList encBits) (encList encBits) p
        have h3 : ((encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length : ℝ) ≤
            3 * ((encOV p).length : ℝ) := by exact_mod_cast (h1.trans (Nat.mul_le_mul_left 3 h2))
        linarith only [h3, hL_enc]
      have hqs_enc_le : ((encList (encList encBits) [p.2]).length : ℝ) ≤ 13 * M * dR := by
        have h1 : (encList (encList encBits) [p.2]).length =
            2 * (encList encBits p.2).length + 1 := by
          simp [encList_cons, encList_nil, length_frame]
        have h1' : ((encList (encList encBits) [p.2]).length : ℝ) =
            2 * ((encList encBits p.2).length : ℝ) + 1 := by exact_mod_cast h1
        have hMd1 : 1 ≤ M * dR := one_le_mul_of_one_le_of_one_le hM1 hd1
        linarith only [h1', hL2_le, hMd1]
      have hinside : M ^ (1 - (1 : ℝ) / q) *
          ((tMax p + (encList (encList encBits) [p.2]).length +
            (encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length + 1 : ℕ) : ℝ) ≤
          (cIdx + 1) * ((3 : ℝ) ^ c + (2 : ℝ) ^ A + 55) * (M ^ (2 - ε₁) * dR ^ E) := by
        have hMd1 : 1 ≤ M * dR := one_le_mul_of_one_le_of_one_le hM1 hd1
        have hgd : gR * (2 * (OV.dim p : ℝ) + 1) ≤ 2 * (M * dR) := by
          have h1 : 2 * (OV.dim p : ℝ) + 1 ≤ 2 * dR := by dsimp only [dR]; linarith
          have h2 := mul_le_mul hg_le_M h1 (by positivity) (by positivity)
          linarith only [h2]
        have hlin : (2 * ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1)) + 1 +
            2 * ((encList encBits p.2).length : ℝ) + 1) ≤ 18 * (M * dR) := by
          dsimp only [gR] at hgd; linarith only [hMd1, hgd, hL2_le]
        have hMq0 : (0 : ℝ) ≤ M ^ (1 - (1 : ℝ) / q) := by positivity
        have hc0 : (0 : ℝ) ≤ (cIdx : ℝ) := Nat.cast_nonneg cIdx
        have hL' : M ^ (1 - (1 : ℝ) / q) *
            (2 * ((ovChunkSize q p : ℝ) * (2 * (OV.dim p : ℝ) + 1)) + 1 +
              2 * ((encList encBits p.2).length : ℝ) + 1) ≤ 18 * (M ^ (2 - ε₁) * dR ^ E) := by
          have := mul_le_mul_of_nonneg_left hlin hMq0
          linarith only [this, hPC_tot]
        have hRest : M ^ (1 - (1 : ℝ) / q) *
            (((encList (encList encBits) [p.2]).length : ℝ) +
              ((encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length : ℝ) + 1) ≤
            32 * (M ^ (2 - ε₁) * dR ^ E) := by
          have hsum : ((encList (encList encBits) [p.2]).length : ℝ) +
              ((encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length : ℝ) + 1 ≤
              32 * (M * dR) := by linarith only [hMd1, hqs_enc_le, hts_enc_le]
          have := mul_le_mul_of_nonneg_left hsum hMq0
          linarith only [this, hPC_tot]
        set X := M ^ (2 - ε₁) * dR ^ E
        have hX0 : 0 ≤ X := by positivity
        have h3c0 : (0 : ℝ) ≤ (3 : ℝ) ^ c := by positivity
        have h2a0 : (0 : ℝ) ≤ (2 : ℝ) ^ A := by positivity
        have h1m := mul_le_mul_of_nonneg_left hPA_tot hc0
        have h2m := mul_le_mul_of_nonneg_left hPB_tot hc0
        have h3m := mul_le_mul_of_nonneg_left hL' hc0
        have h4m := mul_le_mul_of_nonneg_left h1_tot hc0
        dsimp only [tMax]
        push_cast
        dsimp only [dR, X] at h1m h2m h3m h4m hRest hX0 h3c0 h2a0 ⊢
        nlinarith only [h1m, h2m, h3m, h4m, hRest, hX0, h3c0, h2a0, hc0]
      calc _ ≤ (4 * M ^ (1 - (1 : ℝ) / q)) *
            ((tMax p + (encList (encList encBits) [p.2]).length +
              (encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length +
                1 : ℕ) : ℝ) := by
            gcongr
        _ = 4 * (M ^ (1 - (1 : ℝ) / q) *
            ((tMax p + (encList (encList encBits) [p.2]).length +
              (encList (encList encBits) (ovChunkList (ovChunkSize q p) p.1)).length +
                1 : ℕ) : ℝ)) := by
            ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hinside (by norm_num)).trans_eq (by ring)
    have hC0 : 0 ≤ C := by positivity
    have hC_eq : C * (M ^ (2 - ε₁) * dR ^ E) =
        12 * (M ^ (2 - ε₁) * dR ^ E) + Kchk * (M ^ (2 - ε₁) * dR ^ E) +
        4 * (cIdx + 1) * ((3 : ℝ) ^ c + (2 : ℝ) ^ A + 55) * (M ^ (2 - ε₁) * dR ^ E) := by
      dsimp only [C]; ring
    rw [show ((p.1.length + p.2.length + 1 : ℕ) : ℝ) ^ (2 - ε₁) * ((OV.dim p : ℝ) + 1) ^ E =
        M ^ (2 - ε₁) * dR ^ E from rfl, hC_eq]
    dsimp only [M, dR] at hT2 hT3 hL_tot ⊢
    push_cast at hT2 hT3 hL_tot ⊢
    linarith only [hT2, hT3, hL_tot, hC0]

/-- **Lemma 5** (`main.tex:318-320`, recalling [Equi et al., 2020/2023]): under `OVH`, no
multi-query OV index with polynomial preprocessing of `X` can answer queries in time
`O((|X| + 1)^α (|Y| + 1)^β (d + 1)^e)` with `α < 1` or `β < 1`. -/
theorem lemma_ov_indexing_lower_bound (hOVH : OVH) {c e_d : ℕ} {α β : ℝ}
    (hαβ : α < 1 ∨ β < 1) :
    ¬HasMultiQueryIndex (fun X Y : List (List Bool) ↦ (X, Y) ∈ OV)
      (encList encBits) (encList encBits)
      (fun X ↦ ((encList encBits X).length + 1 : ℝ) ^ c)
      (fun X Y ↦ ((X.length : ℝ) + 1) ^ α * ((Y.length : ℝ) + 1) ^ β *
        ((OV.dim (X, Y) : ℝ) + 1) ^ e_d) := by
  intro hIdx
  obtain ⟨ε, hε, e, hOV⟩ := decidableInTimeO_OV_of_ovIndex hαβ hIdx
  exact hOVH ε hε e hOV

/-- Bare-exponent form of **Lemma 5** (`main.tex:318-320`): under `OVH`, no multi-query OV index
with polynomial preprocessing of `X` answers queries in `O(|X|^α |Y|^β)` with `α < 1` or
`β < 1`. -/
theorem lemma_ov_indexing_lower_bound_bare (hOVH : OVH) {c : ℕ} {α β : ℝ}
    (hαβ : α < 1 ∨ β < 1) :
    ¬HasMultiQueryIndex (fun X Y : List (List Bool) ↦ (X, Y) ∈ OV)
      (encList encBits) (encList encBits)
      (fun X ↦ ((encList encBits X).length + 1 : ℝ) ^ c)
      (fun X Y ↦ (X.length : ℝ) ^ α * (Y.length : ℝ) ^ β) := by
  intro hIdx
  refine lemma_ov_indexing_lower_bound hOVH (c := c) (e_d := 0)
    (α := max α 0) (β := max β 0)
    (hαβ.imp (fun h ↦ max_lt h one_pos) (fun h ↦ max_lt h one_pos)) ?_
  refine hIdx.mono (fun _ ↦ le_rfl) (fun X Y ↦ ?_) (fun _ ↦ by positivity) (fun _ _ ↦ by positivity)
  simp only [pow_zero, mul_one]
  exact mul_le_mul (natCast_rpow_le_add_one_rpow_max X.length α)
    (natCast_rpow_le_add_one_rpow_max Y.length β)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)

/-! ### Non-vacuity witness for `HasMultiQueryIndex` on `OV` -/

private def decideOV (p : List (List Bool) × List (List Bool)) : Bool :=
  p.1.any fun a ↦ p.2.any fun b ↦
    (List.range a.length).all fun i ↦ !a.getD i false || !b.getD i false

private lemma decideOV_eq_true_iff (p : List (List Bool) × List (List Bool)) :
    decideOV p = true ↔ p ∈ OV := by
  simp only [decideOV, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', OV, Set.mem_ofPred_eq, OV.orthogonal_iff_forall_lt]

private lemma computableInPolyTime_decideOV :
    ComputableInPolyTime decideOV encOV encBool := by
  open ComputableInPolyTime in
  have horth : ComputableInPolyTime
      (fun q : List Bool × List Bool ↦
        (List.range q.1.length).all fun i ↦ !q.1.getD i false || !q.2.getD i false)
      (encPair encBits encBits) encBool := by
    have htest : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × ℕ ↦
          !z.1.1.getD z.2 false || !z.1.2.getD z.2 false)
        (encPair (encPair encBits encBits) encUnary) encBool := by
      have ha := bitsGetDWithInput
        ((fst (encPair encBits encBits) encUnary).fst')
        (snd (encPair encBits encBits) encUnary) false
      have hb := bitsGetDWithInput
        ((fst (encPair encBits encBits) encUnary).snd')
        (snd (encPair encBits encBits) encUnary) false
      exact (of_finite (encOut := encBool) (fun x : Bool × Bool ↦ !x.1 || !x.2)).comp (ha.prod hb)
    exact allWithEncoding htest id' (range.comp (length_bits.comp (fst encBits encBits)))
  have hinner : ComputableInPolyTime
      (fun q : List (List Bool) × List Bool ↦
        q.1.any fun b ↦ (List.range q.2.length).all fun i ↦
          !q.2.getD i false || !b.getD i false)
      (encPair (encList encBits) encBits) encBool :=
    anyWithEncoding horth (snd (encList encBits) encBits) (fst (encList encBits) encBits)
  exact anyWithEncoding hinner (snd (encList encBits) (encList encBits))
    (fst (encList encBits) (encList encBits))

/-- Non-vacuity witness: `HasMultiQueryIndex` on `OV` is genuinely inhabited by a polynomial-time
multi-tape Turing machine with linear preprocessing and per-query time
`O(((|X| + 1) (|Y| + 1) (d + 1)) ^ D)`. -/
theorem exists_hasMultiQueryIndex_ov_poly :
    ∃ D : ℕ, HasMultiQueryIndex (fun X Y : List (List Bool) ↦ (X, Y) ∈ OV)
      (encList encBits) (encList encBits)
      (fun X ↦ ((encList encBits X).length + 1 : ℝ))
      (fun X Y ↦ ((X.length : ℝ) + 1) ^ D * ((Y.length : ℝ) + 1) ^ D *
        ((OV.dim (X, Y) : ℝ) + 1) ^ D) := by
  let encS := encPair (encList encBits) encBool
  let nextFn : (List (List Bool) × Bool) × List (List Bool) → List (List Bool) × Bool :=
    fun p ↦ (p.1.1, p.1.2 || decideOV (p.1.1, p.2))
  have hnext_poly : ComputableInPolyTime nextFn (encPair encS (encList encBits)) encS := by
    open ComputableInPolyTime in
    have hX := (fst encS (encList encBits)).fst'
    have hacc := (fst encS (encList encBits)).snd'
    have hY := snd encS (encList encBits)
    have hdec := computableInPolyTime_decideOV.comp (hX.prod hY)
    exact hX.prod
      ((of_finite (encOut := encBool) (fun b : Bool × Bool ↦ b.1 || b.2)).comp (hacc.prod hdec))
  obtain ⟨cN, dN, _, _, _, tmN, htmN⟩ := Internal.NormalForm.polyTime hnext_poly
  obtain ⟨cE, hE⟩ := computableInTimeAndSpace_of_const
    (encIn := encPair encS (encList encBits)) (encOut := encUnit) ()
  obtain ⟨cF, htmF⟩ := Internal.NormalForm.linear (ComputableInDegree.snd (encList encBits) encBool)
  let encIn := encPair (encList encBits) (encList (encList encBits))
  let encInW : List (List Bool) × List (List (List Bool)) ↪ List Bool :=
    { toFun := fun p ↦ encPair encS (encList (encList encBits)) ((p.1, false), p.2)
      inj' := fun _ _ h ↦ by
        have h' := (encPair encS (encList (encList encBits))).injective h
        exact Prod.ext (congrArg (fun z ↦ z.1.1) h') (congrArg (fun z ↦ z.2) h') }
  have hst_inv : ∀ (X : List (List Bool)) (qs : List (List (List Bool))) (j : ℕ),
      streamState (X, false) nextFn qs j =
        (X, (qs.take j).any fun Y ↦ decideOV (X, Y)) := by
    intro X qs j
    induction j with
    | zero => simp [streamState]
    | succ j ih =>
      by_cases hj : j < qs.length
      · rw [streamState_succ _ _ _ hj, ih, List.take_succ_eq_append_getElem hj, List.any_append]
        simp [nextFn]
      · have h1 : qs.take (j + 1) = qs.take j := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        simpa [streamState, h1] using ih
  let lMax : List (List Bool) × List (List (List Bool)) → ℕ :=
    fun p ↦ 5 * (encPair (encList encBits) (encList (encList encBits)) p).length + 6
  let D : ℕ := max dN 1
  let roundCost : List (List Bool) × List (List (List Bool)) → ℕ → ℕ := fun p j ↦
    (cN + 2 * cE + 10) *
      (4 * (encList encBits p.1).length + 2 * (encList encBits (p.2.getD j [])).length + 10) ^ D
  obtain ⟨c0, htidy⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := fun p : List (List Bool) × List (List (List Bool)) ↦
      p.2.any fun Y ↦ decideOV (p.1, Y))
    (encA := encList encBits) (encS := encS) (encE := encUnit) (encF := encBool)
    (encIn := encInW) (encOut := encBool)
    Internal.NativeCompiler.frameValueReader (fun a ↦ frame (encList encBits a))
    (fun a ↦ frame_ne_nil (encList encBits a))
    (fun a rest ↦ Internal.NativeCompiler.read_frameValueReader (encList encBits a) rest)
    (init := fun p : List (List Bool) × List (List (List Bool)) ↦ (p.1, false))
    (elems := Prod.snd)
    (fun _ ↦ by dsimp [encInW]; rw [encPair_apply]; rfl)
    ⟨_, _, inferInstance, tmN, htmN⟩
    hE.computableTidilyInTimeAndSpace
    htmF
    (fun p ↦ by
      have hst := hst_inv p.1 p.2 p.2.length
      rw [List.take_length] at hst
      simp only [streamEmit_const_nil, List.nil_append, encUnit_apply, hst])
    (roundCost := roundCost)
    (sMax := fun p ↦ (cN + 2 * cE + 10) * (lMax p + 1) ^ D)
    (lMax := lMax)
    (fun p j hj ↦ by
      have hst0 := hst_inv p.1 p.2 j
      have hst1 := hst_inv p.1 p.2 (j + 1)
      have hget : p.2.getD j [] = p.2[j] := by simp [List.getD_eq_getElem?_getD, hj]
      have hpair_le : (encPair encS (encList encBits)
            (streamState (p.1, false) nextFn p.2 j, p.2[j])).length + 1 ≤
          4 * (encList encBits p.1).length + 2 * (encList encBits p.2[j]).length + 10 := by
        rw [hst0]; simp only [encS, length_encPair, encBool_apply, List.length_singleton]
        omega
      have hpow_le : ((encPair encS (encList encBits)
            (streamState (p.1, false) nextFn p.2 j, p.2[j])).length + 1) ^ dN ≤
          (4 * (encList encBits p.1).length + 2 * (encList encBits p.2[j]).length + 10) ^ D :=
        (Nat.pow_le_pow_left hpair_le dN).trans
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have hlin : 4 * (encList encBits p.1).length +
            2 * (encList encBits p.2[j]).length + 10 ≤
          (4 * (encList encBits p.1).length +
            2 * (encList encBits p.2[j]).length + 10) ^ D :=
        Nat.le_self_pow (by omega) _
      have hs0 : (encS (streamState (p.1, false) nextFn p.2 j)).length =
          2 * (encList encBits p.1).length + 2 := by
        rw [hst0]; simp [encS, encBool_apply]
      have hs1 : (encS (streamState (p.1, false) nextFn p.2 (j + 1))).length =
          2 * (encList encBits p.1).length + 2 := by
        rw [hst1]; simp [encS, encBool_apply]
      dsimp only [roundCost]
      rw [hget, hs0, hs1]
      set W := (4 * (encList encBits p.1).length + 2 * (encList encBits p.2[j]).length + 10) ^ D
      have h1 : 1 ≤ W := Nat.one_le_pow _ _ (by omega)
      have hm1 : cN * ((encPair encS (encList encBits)
            (streamState (p.1, false) nextFn p.2 j, p.2[j])).length + 1) ^ dN ≤ cN * W :=
        Nat.mul_le_mul_left cN hpow_le
      have hm2 : 2 * cE ≤ 2 * cE * W := Nat.le_mul_of_pos_right (2 * cE) h1
      have hWlin : 4 * (encList encBits p.1).length + 2 * (encList encBits p.2[j]).length + 10 ≤
        W :=
        hlin
      have hexp : (cN + 2 * cE + 10) * W = cN * W + 2 * cE * W + 10 * W := by ring
      omega)
    (fun p j hj ↦ by
      have hst0 := hst_inv p.1 p.2 j
      have h2 : (encList encBits p.2[j]).length ≤
          (encPair (encList encBits) (encList (encList encBits)) p).length :=
        (length_le_encList_of_mem (encList encBits) (List.getElem_mem hj)).trans
          (length_le_encPair_right _ _ p)
      rw [length_encPair] at h2
      have hpair_le : (encPair encS (encList encBits)
            (streamState (p.1, false) nextFn p.2 j, p.2[j])).length + 1 ≤ lMax p + 1 := by
        rw [hst0]; simp only [encS, length_encPair, encBool_apply, List.length_singleton, lMax]
        omega
      have hpow_le : ((encPair encS (encList encBits)
            (streamState (p.1, false) nextFn p.2 j, p.2[j])).length + 1) ^ dN ≤
          (lMax p + 1) ^ D :=
        (Nat.pow_le_pow_left hpair_le dN).trans
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have h1_le : 1 ≤ (lMax p + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hm1 := Nat.mul_le_mul_left cN hpow_le
      have hm2 := Nat.mul_le_mul_left (2 * cE) h1_le
      have hexp : (cN + 2 * cE + 10) * (lMax p + 1) ^ D =
          cN * (lMax p + 1) ^ D + 2 * cE * (lMax p + 1) ^ D + 10 * (lMax p + 1) ^ D := by ring
      omega)
    (fun p j _ ↦ by
      rw [hst_inv]; simp only [encS, length_encPair, encBool_apply, List.length_singleton, lMax]
      have := length_le_encPair_left (encList encBits) (encList (encList encBits)) p
      omega)
    (fun p j hj ↦ by
      have := (length_le_encList_of_mem (encList encBits) (List.getElem_mem hj)).trans
        (length_le_encPair_right (encList encBits) (encList (encList encBits)) p)
      dsimp only [lMax]; omega)
  have hwrap : ComputableInO (id : List (List Bool) × List (List (List Bool)) → _) encIn encInW
      (fun p ↦ (encIn p).length) (fun p ↦ (encIn p).length) := by
    have h := ((ComputableInO.fst (encList encBits) (encList (encList encBits))).prod
      (ComputableInO.constZero (encIn := encIn) (encMid := encBool) false)).prod
      (ComputableInO.snd (encList encBits) (encList (encList encBits)))
    exact (h.mono 3 (fun _ ↦ by dsimp only [encIn]; omega)
      (fun _ ↦ by dsimp only [encIn]; omega)).of_enc_eq fun _ ↦ rfl
  let Tbound : List (List Bool) × List (List (List Bool)) → ℕ := fun p ↦
    cF * (2 * (encList encBits p.1).length + 3) + (encInW p).length +
      (∑ j ∈ Finset.range p.2.length, roundCost p j) + lMax p + 1
  have hstream_inO : ComputableInO
      (fun p : List (List Bool) × List (List (List Bool)) ↦
        p.2.any fun Y ↦ decideOV (p.1, Y))
      encInW encBool Tbound (fun p ↦ Tbound p + (cN + 2 * cE + 10) * (lMax p + 1) ^ D) := by
    refine ComputableInO.of_bounds
      (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace htidy) (c0 + 1)
      (fun p ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_)
    · have hst := hst_inv p.1 p.2 p.2.length
      have hs : (encS (streamState (p.1, false) nextFn p.2 p.2.length)).length + 1 =
          2 * (encList encBits p.1).length + 3 := by
        rw [hst]; simp [encS, encBool_apply]
      rw [hs]; dsimp only [Tbound]
      exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
    · have hst := hst_inv p.1 p.2 p.2.length
      have hs : (encS (streamState (p.1, false) nextFn p.2 p.2.length)).length + 1 =
          2 * (encList encBits p.1).length + 3 := by
        rw [hst]; simp [encS, encBool_apply]
      rw [hs]; dsimp only [Tbound]
      exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
    · simp only [encBool_apply, List.length_singleton]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hcomp := hstream_inO.comp hwrap
  have hspec : ∀ p : List (List Bool) × List (List (List Bool)),
      p ∈ { p : List (List Bool) × List (List (List Bool)) | ∃ q ∈ p.2, (p.1, q) ∈ OV } ↔
        (p.2.any fun Y ↦ decideOV (p.1, Y)) = true := by
    intro p
    simp only [Set.mem_ofPred_eq, List.any_eq_true, decideOV_eq_true_iff]
  refine ⟨D, (DecidableInTimeO.of_computableInO hcomp hspec (T := fun p ↦
      (((encIn p).length + Tbound p : ℕ) : ℝ)) fun _ ↦ le_rfl).mono
    (4 * cF + 25 + (cN + 2 * cE + 10) * 22 ^ D) (fun p ↦ ?_) (fun p ↦ ?_)⟩
  · have hsum_rc : ((∑ j ∈ Finset.range p.2.length, roundCost p j : ℕ) : ℝ) ≤
        ((cN + 2 * cE + 10) * 22 ^ D : ℝ) *
          (p.2.map fun Y ↦ ((p.1.length : ℝ) + 1) ^ D * ((Y.length : ℝ) + 1) ^ D *
            ((OV.dim (p.1, Y) : ℝ) + 1) ^ D).sum := by
      have hterm : ∀ j (hj : j < p.2.length),
          (roundCost p j : ℝ) ≤ ((cN + 2 * cE + 10) * 22 ^ D : ℝ) *
            (((p.1.length : ℝ) + 1) ^ D * ((p.2[j].length : ℝ) + 1) ^ D *
              ((OV.dim (p.1, p.2[j]) : ℝ) + 1) ^ D) := by
        intro j hj
        have hget : p.2.getD j [] = p.2[j] := by simp [List.getD_eq_getElem?_getD, hj]
        set Y := p.2[j]
        have hXenc : (encList encBits p.1).length ≤ p.1.length * (2 * OV.dim (p.1, Y) + 1) :=
          length_encList_bits_le_of_forall_le fun v hv ↦
            le_listMax (f := List.length) (List.mem_append_left Y hv)
        have hYenc : (encList encBits Y).length ≤ Y.length * (2 * OV.dim (p.1, Y) + 1) :=
          length_encList_bits_le_of_forall_le fun v hv ↦
            le_listMax (f := List.length) (List.mem_append_right p.1 hv)
        have hbase : 4 * (encList encBits p.1).length + 2 * (encList encBits Y).length + 10 ≤
            22 * ((p.1.length + 1) * (Y.length + 1) * (OV.dim (p.1, Y) + 1)) := by
          have h1 : p.1.length * (2 * OV.dim (p.1, Y) + 1) ≤
              2 * ((p.1.length + 1) * (Y.length + 1) * (OV.dim (p.1, Y) + 1)) := by
            have ha : p.1.length ≤ (p.1.length + 1) * (Y.length + 1) :=
              (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
            have hb : 2 * OV.dim (p.1, Y) + 1 ≤ 2 * (OV.dim (p.1, Y) + 1) := by omega
            calc p.1.length * (2 * OV.dim (p.1, Y) + 1)
                ≤ ((p.1.length + 1) * (Y.length + 1)) * (2 * (OV.dim (p.1, Y) + 1)) :=
                  Nat.mul_le_mul ha hb
              _ = _ := by ring
          have h2 : Y.length * (2 * OV.dim (p.1, Y) + 1) ≤
              2 * ((p.1.length + 1) * (Y.length + 1) * (OV.dim (p.1, Y) + 1)) := by
            have ha : Y.length ≤ (p.1.length + 1) * (Y.length + 1) :=
              (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
            have hb : 2 * OV.dim (p.1, Y) + 1 ≤ 2 * (OV.dim (p.1, Y) + 1) := by omega
            calc Y.length * (2 * OV.dim (p.1, Y) + 1)
                ≤ ((p.1.length + 1) * (Y.length + 1)) * (2 * (OV.dim (p.1, Y) + 1)) :=
                  Nat.mul_le_mul ha hb
              _ = _ := by ring
          have h3 : 1 ≤ (p.1.length + 1) * (Y.length + 1) * (OV.dim (p.1, Y) + 1) :=
            Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
          omega
        have hnat : roundCost p j ≤ (cN + 2 * cE + 10) * 22 ^ D *
            ((p.1.length + 1) ^ D * (Y.length + 1) ^ D * (OV.dim (p.1, Y) + 1) ^ D) := by
          dsimp only [roundCost]; rw [hget]
          calc _ ≤ (cN + 2 * cE + 10) *
                (22 * ((p.1.length + 1) * (Y.length + 1) * (OV.dim (p.1, Y) + 1))) ^ D :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase D)
            _ = _ := by rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; ring
        exact_mod_cast hnat
      have hlist_sum_gen : ∀ {α : Type} (d0 : α) (f : α → ℝ) (l : List α),
          (l.map f).sum = ∑ j ∈ Finset.range l.length, f (l.getD j d0) := by
        intro α d0 f l
        induction l using List.reverseRecOn with
        | nil => simp
        | append_singleton l a ih =>
          rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            List.length_append, List.length_singleton, Finset.sum_range_succ, ih]
          have hlast : (l ++ [a]).getD l.length d0 = a := by
            simp [List.getD_eq_getElem?_getD]
          rw [hlast]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjl : j < l.length := Finset.mem_range.mp hj
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl]
      have hmap_eq := hlist_sum_gen ([] : List (List Bool)) (fun Y : List (List Bool) ↦
        ((p.1.length : ℝ) + 1) ^ D * ((Y.length : ℝ) + 1) ^ D *
          ((OV.dim (p.1, Y) : ℝ) + 1) ^ D) p.2
      rw [hmap_eq, Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' : j < p.2.length := Finset.mem_range.mp hj
      have hget : p.2.getD j [] = p.2[j] := by simp [List.getD_eq_getElem?_getD, hj']
      rw [hget]
      exact hterm j hj'
    have hInW_len : (encInW p).length ≤ 4 * (encIn p).length + 6 := by
      change (encPair encS (encList (encList encBits)) ((p.1, false), p.2)).length ≤
        4 * (encIn p).length + 6
      simp only [encIn, encS, length_encPair, encBool_apply, List.length_singleton]
      omega
    have hS0 : 0 ≤ (p.2.map fun Y ↦ ((p.1.length : ℝ) + 1) ^ D * ((Y.length : ℝ) + 1) ^ D *
        ((OV.dim (p.1, Y) : ℝ) + 1) ^ D).sum := by
      induction p.2 with
      | nil => simp
      | cons Y rest ih => simp only [List.map_cons, List.sum_cons]; positivity
    have hX0 : (0 : ℝ) ≤ ((encList encBits p.1).length : ℝ) + 1 := by positivity
    have hL0 : (0 : ℝ) ≤ ((encIn p).length : ℝ) := Nat.cast_nonneg _
    have hInW' : ((encInW p).length : ℝ) ≤ 4 * ((encIn p).length : ℝ) + 6 := by
      exact_mod_cast hInW_len
    have hcF0 : (0 : ℝ) ≤ (cF : ℝ) := Nat.cast_nonneg cF
    have hK0 : (0 : ℝ) ≤ ((cN + 2 * cE + 10) * 22 ^ D : ℝ) := by positivity
    set X := ((encList encBits p.1).length : ℝ) + 1
    set S := (p.2.map fun Y ↦ ((p.1.length : ℝ) + 1) ^ D * ((Y.length : ℝ) + 1) ^ D *
      ((OV.dim (p.1, Y) : ℝ) + 1) ^ D).sum
    set L := ((encIn p).length : ℝ)
    have hK_def : ((4 * cF + 25 + (cN + 2 * cE + 10) * 22 ^ D : ℕ) : ℝ) =
        4 * (cF : ℝ) + 25 + ((cN + 2 * cE + 10) * 22 ^ D : ℝ) := by push_cast; ring
    have hRHS_eq : ((4 * cF + 25 + (cN + 2 * cE + 10) * 22 ^ D : ℕ) : ℝ) * (X + S + L) +
        ((4 * cF + 25 + (cN + 2 * cE + 10) * 22 ^ D : ℕ) : ℝ) =
        (4 * (cF : ℝ) * X + 4 * (cF : ℝ) * S + 4 * (cF : ℝ) * L + 4 * (cF : ℝ)) +
        (25 * X + 25 * S + 25 * L + 25) +
        (((cN + 2 * cE + 10) * 22 ^ D : ℝ) * X + ((cN + 2 * cE + 10) * 22 ^ D : ℝ) * S +
          ((cN + 2 * cE + 10) * 22 ^ D : ℝ) * L + ((cN + 2 * cE + 10) * 22 ^ D : ℝ)) := by
      rw [hK_def]; ring
    have hterm_cF : (cF : ℝ) * (2 * ((encList encBits p.1).length : ℝ) + 3) ≤
        4 * (cF : ℝ) * X + 4 * (cF : ℝ) := by
      have : 2 * ((encList encBits p.1).length : ℝ) + 3 ≤ 4 * X + 4 := by dsimp only [X]; linarith
      have hmul := mul_le_mul_of_nonneg_left this hcF0
      linarith only [hmul]
    have hnn1 : 0 ≤ 4 * (cF : ℝ) * S := by positivity
    have hnn2 : 0 ≤ 4 * (cF : ℝ) * L := by positivity
    have hnn3 : 0 ≤ ((cN + 2 * cE + 10) * 22 ^ D : ℝ) * X := by positivity
    have hnn4 : 0 ≤ ((cN + 2 * cE + 10) * 22 ^ D : ℝ) * L := by positivity
    have hgoal_rhs : ((4 * cF + 25 + (cN + 2 * cE + 10) * 22 ^ D : ℕ) : ℝ) *
        ((((encList encBits p.1).length : ℝ) + 1) +
          (p.2.map fun q ↦ ((p.1.length : ℝ) + 1) ^ D * ((q.length : ℝ) + 1) ^ D *
            ((OV.dim (p.1, q) : ℝ) + 1) ^ D).sum +
          ((encPair (encList encBits) (encList (encList encBits)) p).length : ℝ)) +
        ((4 * cF + 25 + (cN + 2 * cE + 10) * 22 ^ D : ℕ) : ℝ) =
        ((4 * cF + 25 + (cN + 2 * cE + 10) * 22 ^ D : ℕ) : ℝ) * (X + S + L) +
        ((4 * cF + 25 + (cN + 2 * cE + 10) * 22 ^ D : ℕ) : ℝ) := rfl
    rw [hgoal_rhs, hRHS_eq]
    dsimp only [Tbound, lMax, encIn]
    push_cast
    dsimp only [L] at hInW' hL0 ⊢
    dsimp only [encIn] at hInW' hL0 ⊢
    dsimp only [S] at hsum_rc hS0 ⊢
    dsimp only [X] at hX0 hterm_cF ⊢
    rw [Nat.cast_sum] at hsum_rc
    linarith only [hsum_rc, hInW', hterm_cF, hS0, hX0, hL0, hK0, hnn1, hnn2, hnn3, hnn4]
  · have hS0 : 0 ≤ (p.2.map fun Y ↦ ((p.1.length : ℝ) + 1) ^ D * ((Y.length : ℝ) + 1) ^ D *
        ((OV.dim (p.1, Y) : ℝ) + 1) ^ D).sum := by
      induction p.2 with
      | nil => simp
      | cons Y rest ih => simp only [List.map_cons, List.sum_cons]; positivity
    positivity

end Lemma5

end Papers.arxiv_2607_08566
