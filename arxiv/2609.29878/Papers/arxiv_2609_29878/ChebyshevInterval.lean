module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Disproving Conjectures on the Davenport and Narkiewicz Constants",
arXiv:2609.29878v5, https://arxiv.org/abs/2609.29878v5.
Original paper copyright (c) 2026 Guoqing Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

/-!
# Computable Rational-Interval Verifier for Chebyshev's $\psi(x)$ (`arXiv:2609.29878`)

Defines the pure `Nat`/`Bool` rational-interval upper-bound functions `floorLog2Small`, `fpStep`,
`logPrimeUp`, `lamUp`, `sumLamUpBin`, `checkCoarseStep`, `checkCoarseBin`, `checkCoarse`, and
`checkSeg` used to certify
$\psi(x) < \min\{1.03883\,x,\; 1.01624\,x + 1.42620\sqrt{x}\}$ on $[2, 458752)$ for
`\label{ub:lem:lcm}` of Guoqing Wang, *Disproving Conjectures on the Davenport and Narkiewicz
Constants* (`arXiv:2609.29878`).

Using direct primitive `Nat` operations (`Nat.ble`/`Nat.blt`/`Nat.beq`/`Nat.mod`/`Nat.div`/
`Nat.add`/`Nat.mul`/`Nat.sub`), prime-power divisibility checks, and a primorial `Nat.gcd` filter
keeps kernel verification within tight heartbeat budgets before importing real analysis in
`ChebyshevTableCore`.

## Main declarations

- `Papers.«arxiv-2609.29878».logPrimeUp`, `Papers.«arxiv-2609.29878».lamUp`
- `Papers.«arxiv-2609.29878».checkCoarse`, `Papers.«arxiv-2609.29878».checkSeg`
- `Papers.«arxiv-2609.29878».checkSeg_append`

## Source correspondence

`arXiv:2609.29878`
(`Disproving_Conjectures_on_the_Davenport_and_Narkiewicz_Constants-for_Arxiv-11-2.tex`):
- Section 6 (`\label{ub:lem:lcm}`, lines 1362–1376): finite-range verification on $[2, e^{13})$.
-/

public section

namespace Papers.arxiv_2609_29878

private theorem cond_bool_eq.{u} {α : Type u} (b : Bool) (t f : α) :
    cond b t f = if b then t else f := by
  cases b <;> rfl

private theorem cond_blt_eq.{u} {α : Type u} (a b : Nat) (t f : α) :
    cond (Nat.blt a b) t f = if a < b then t else f := by
  cases h : Nat.blt a b with
  | true => simp [Nat.blt_eq.mp h]
  | false =>
    have hnot : ¬ a < b := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; contradiction
    simp [hnot]

private theorem cond_ble_eq.{u} {α : Type u} (a b : Nat) (t f : α) :
    cond (Nat.ble a b) t f = if a ≤ b then t else f := by
  cases h : Nat.ble a b with
  | true => simp [Nat.ble_eq.mp h]
  | false =>
    have hnot : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; contradiction
    simp [hnot]

private theorem cond_beq_eq.{u} {α : Type u} (a b : Nat) (t f : α) :
    cond (Nat.beq a b) t f = if a = b then t else f := by
  cases h : Nat.beq a b with
  | true => simp [Nat.beq_eq.mp h]
  | false =>
    have hnot : a ≠ b := fun heq => by rw [Nat.beq_eq.mpr heq] at h; contradiction
    simp [hnot]

private theorem cond_beq_bool_eq.{u} {α : Type u} (a b : Nat) (t f : α) :
    cond (Nat.beq a b) t f = if a == b then t else f := by
  cases h : Nat.beq a b with
  | true =>
    have h' : (a == b) = true := h
    simp [h']
  | false =>
    have h' : (a == b) = false := h
    simp [h']

/-- Floor of $\log_2 p$ on $[2, 458752]$. -/
@[expose] def floorLog2Small (p : Nat) : Nat :=
  cond (Nat.blt p 16)
    (cond (Nat.blt p 4)
      (cond (Nat.blt p 2) 0 1)
      (cond (Nat.blt p 8) 2 3))
    (cond (Nat.blt p 256)
      (cond (Nat.blt p 64)
        (cond (Nat.blt p 32) 4 5)
        (cond (Nat.blt p 128) 6 7))
      (cond (Nat.blt p 4096)
        (cond (Nat.blt p 1024)
          (cond (Nat.blt p 512) 8 9)
          (cond (Nat.blt p 2048) 10 11))
        (cond (Nat.blt p 65536)
          (cond (Nat.blt p 16384)
            (cond (Nat.blt p 8192) 12 13)
            (cond (Nat.blt p 32768) 14 15))
          (cond (Nat.blt p 262144)
            (cond (Nat.blt p 131072) 16 17)
            (cond (Nat.blt p 524288) 18 19)))))

theorem floorLog2Small_def (p : Nat) :
    floorLog2Small p =
      if p < 16 then
        if p < 4 then (if p < 2 then 0 else 1)
        else (if p < 8 then 2 else 3)
      else if p < 256 then
        if p < 64 then (if p < 32 then 4 else 5)
        else (if p < 128 then 6 else 7)
      else if p < 4096 then
        if p < 1024 then (if p < 512 then 8 else 9)
        else (if p < 2048 then 10 else 11)
      else if p < 65536 then
        if p < 16384 then (if p < 8192 then 12 else 13)
        else (if p < 32768 then 14 else 15)
      else
        if p < 262144 then (if p < 131072 then 16 else 17)
        else (if p < 524288 then 18 else 19) := by
  unfold floorLog2Small
  simp only [cond_blt_eq]

/-- One squaring-and-renormalization step in 32-bit fixed-point arithmetic. -/
@[expose] def fpStep (st : Nat × Nat) : Nat × Nat :=
  let sq := Nat.add 1 (Nat.div (Nat.mul st.2 st.2) 4294967296)
  cond (Nat.ble 8589934592 sq)
    (Nat.add 1 (Nat.mul 2 st.1), Nat.add 1 (Nat.div sq 2))
    (Nat.mul 2 st.1, sq)

theorem fpStep_def (st : Nat × Nat) :
    fpStep st =
      let sq := st.2 * st.2 / 4294967296 + 1
      if 8589934592 ≤ sq then (2 * st.1 + 1, sq / 2 + 1)
      else (2 * st.1, sq) := by
  unfold fpStep
  simp only [cond_ble_eq]
  change (if 8589934592 ≤ 1 + st.2 * st.2 / 4294967296 then
      (1 + 2 * st.1, 1 + (1 + st.2 * st.2 / 4294967296) / 2)
    else (2 * st.1, 1 + st.2 * st.2 / 4294967296)) = _
  simp only [Nat.add_comm 1 _]

/-- `k`-fold iteration of `fpStep`. -/
@[expose] def fpIterate : Nat → Nat × Nat → Nat × Nat
  | 0, st => st
  | k + 1, st => fpIterate k (fpStep st)

@[simp]
theorem fpIterate_zero (st : Nat × Nat) : fpIterate 0 st = st := rfl

theorem fpIterate_succ (k : Nat) (st : Nat × Nat) :
    fpIterate (k + 1) st = fpIterate k (fpStep st) := rfl

/-- Rational upper bound on $10^9 \log p$ for $2 \le p \le 458752$. -/
@[expose] def logPrimeUp (p : Nat) : Nat :=
  let b := floorLog2Small p
  cond (Nat.blt p 200)
    (let st := fpIterate 16 (b, Nat.mul p (Nat.pow 2 (Nat.sub 32 b)))
     Nat.div (Nat.add 65535 (Nat.mul 693147181 (Nat.add 1 st.1))) 65536)
    (let m := Nat.sub (Nat.div (Nat.mul 128 p) (Nat.pow 2 b)) 128
     Nat.add (Nat.mul 693147181 b)
       (Nat.div (Nat.add 127 (Nat.mul 1000000000 (Nat.add 1 m))) 128))

theorem logPrimeUp_def (p : Nat) :
    logPrimeUp p =
      let b := floorLog2Small p
      if p < 200 then
        let st := fpIterate 16 (b, p * 2 ^ (32 - b))
        ((st.1 + 1) * 693147181 + 65535) / 65536
      else
        let m := (p * 128) / (2 ^ b) - 128
        b * 693147181 + ((m + 1) * 1000000000 + 127) / 128 := by
  unfold logPrimeUp
  simp only [cond_blt_eq]
  change (if p < 200 then
      let st := fpIterate 16 (floorLog2Small p, p * 2 ^ (32 - floorLog2Small p))
      (65535 + 693147181 * (1 + st.1)) / 65536
    else
      let m := (128 * p) / 2 ^ floorLog2Small p - 128
      693147181 * floorLog2Small p + (127 + 1000000000 * (1 + m)) / 128) = _
  simp only [Nat.add_comm 65535 _, Nat.add_comm 1 _, Nat.add_comm 127 _,
    Nat.mul_comm 693147181 _, Nat.mul_comm 128 p, Nat.mul_comm 1000000000 _]

/-- MetaM-exposed fueled Euclidean GCD reducing to `Nat.gcd` unconditionally. -/
@[expose] def gcdFuel : Nat → Nat → Nat → Nat
  | 0, a, b => Nat.gcd a b
  | fuel + 1, a, b =>
      cond (Nat.beq a 0) b
        (let r1 := Nat.mod b a
         cond (Nat.beq r1 0) a
           (let r2 := Nat.mod a r1
            cond (Nat.beq r2 0) r1 (gcdFuel fuel r2 r1)))

theorem gcdFuel_eq_gcd : ∀ (fuel a b : Nat), gcdFuel fuel a b = Nat.gcd a b
  | 0, _, _ => rfl
  | fuel + 1, a, b => by
      dsimp only [gcdFuel]
      simp only [cond_beq_eq]
      change (if a = 0 then b
        else if b % a = 0 then a
        else if a % (b % a) = 0 then b % a
        else gcdFuel fuel (a % (b % a)) (b % a)) = Nat.gcd a b
      by_cases ha : a = 0
      · subst ha; simp
      · simp only [ha, ite_false]
        by_cases hr1 : b % a = 0
        · have h1 : Nat.gcd a b = a := by rw [Nat.gcd_rec, hr1, Nat.gcd_zero_left]
          simp [hr1, h1]
        · simp only [hr1, ite_false]
          by_cases hr2 : a % (b % a) = 0
          · have h1 := Nat.gcd_rec a b
            have h2 := Nat.gcd_rec (b % a) a
            rw [h1, h2, hr2, Nat.gcd_zero_left]
            simp
          · simp only [hr2, ite_false]
            rw [gcdFuel_eq_gcd fuel, ← Nat.gcd_rec (b % a) a, ← Nat.gcd_rec a b]

/-- All 114 primes in $[29, 677]$. -/
@[expose] def smallPrimes29to677 : List Nat :=
  [ 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
    173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
    251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
    337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
    421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
    503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599,
    601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677 ]

/-- Base-$10^{75}$ constructor for the primorial $\prod_{29 \le p \le 677} p$. -/
@[expose] def bigNat4 (a3 a2 a1 a0 : Nat) : Nat :=
  ((a3 * 10 ^ 75 + a2) * 10 ^ 75 + a1) * 10 ^ 75 + a0

/-- The primorial $\prod_{29 \le p \le 677,\, p\text{ prime}} p$. -/
@[expose] def prim29to677 : Nat :=
  bigNat4
    263762964671594802066387295437916738388135186976845
    801232709929613560123656198571326772649158154452171581694594554793539099264
    283111195675667821017413935906853497793809932566545574920502453245375487929
    443768385719883191999091580792324466048062120328452168551787108297836673613

/-- Rational upper bound on $10^9 \Lambda(n)$ for $n \le 458752$, using direct prime-power
divisibility up to $23$ followed by a single primorial GCD against `prim29to677`. -/
@[expose] def lamUp (n : Nat) : Nat :=
  cond (Nat.blt n 2) 0
    (cond (Nat.beq (Nat.mod n 2) 0) (cond (Nat.beq (Nat.mod 524288 n) 0) (logPrimeUp 2) 0)
    (cond (Nat.beq (Nat.mod n 3) 0) (cond (Nat.beq (Nat.mod 531441 n) 0) (logPrimeUp 3) 0)
    (cond (Nat.beq (Nat.mod n 5) 0) (cond (Nat.beq (Nat.mod 1953125 n) 0) (logPrimeUp 5) 0)
    (cond (Nat.beq (Nat.mod n 7) 0) (cond (Nat.beq (Nat.mod 823543 n) 0) (logPrimeUp 7) 0)
    (cond (Nat.beq (Nat.mod n 11) 0) (cond (Nat.beq (Nat.mod 1771561 n) 0) (logPrimeUp 11) 0)
    (cond (Nat.beq (Nat.mod n 13) 0) (cond (Nat.beq (Nat.mod 4826809 n) 0) (logPrimeUp 13) 0)
    (cond (Nat.beq (Nat.mod n 17) 0) (cond (Nat.beq (Nat.mod 1419857 n) 0) (logPrimeUp 17) 0)
    (cond (Nat.beq (Nat.mod n 19) 0) (cond (Nat.beq (Nat.mod 2476099 n) 0) (logPrimeUp 19) 0)
    (cond (Nat.beq (Nat.mod n 23) 0) (cond (Nat.beq (Nat.mod 6436343 n) 0) (logPrimeUp 23) 0)
      (let g := gcdFuel 20 n prim29to677
       cond (Nat.beq g 1) (logPrimeUp n)
         (cond (Nat.blt 677 g) 0
           (cond (Nat.beq n g) (logPrimeUp g)
             (let g2 := Nat.mul g g
              cond (Nat.beq n g2) (logPrimeUp g)
                (cond (Nat.beq n (Nat.mul g2 g)) (logPrimeUp g) 0))))))))))))))

theorem lamUp_def (n : Nat) :
    lamUp n =
      if n < 2 then 0
      else if n % 2 = 0 then (if 524288 % n = 0 then logPrimeUp 2 else 0)
      else if n % 3 = 0 then (if 531441 % n = 0 then logPrimeUp 3 else 0)
      else if n % 5 = 0 then (if 1953125 % n = 0 then logPrimeUp 5 else 0)
      else if n % 7 = 0 then (if 823543 % n = 0 then logPrimeUp 7 else 0)
      else if n % 11 = 0 then (if 1771561 % n = 0 then logPrimeUp 11 else 0)
      else if n % 13 = 0 then (if 4826809 % n = 0 then logPrimeUp 13 else 0)
      else if n % 17 = 0 then (if 1419857 % n = 0 then logPrimeUp 17 else 0)
      else if n % 19 = 0 then (if 2476099 % n = 0 then logPrimeUp 19 else 0)
      else if n % 23 = 0 then (if 6436343 % n = 0 then logPrimeUp 23 else 0)
      else
        let g := Nat.gcd n prim29to677
        if g = 1 then logPrimeUp n
        else if 677 < g then 0
        else if n = g then logPrimeUp g
        else if n = g * g then logPrimeUp g
        else if n = (g * g) * g then logPrimeUp g
        else 0 := by
  unfold lamUp
  simp only [cond_blt_eq, cond_beq_eq, gcdFuel_eq_gcd]
  rfl

/-- Binary-tree summation of `lamUp` on $[\mathrm{lo}, \mathrm{hi})$. -/
@[expose] def sumLamUpBin : Nat → Nat → Nat → Nat
  | fuel, lo, hi =>
      cond (Nat.ble hi lo) 0
        (cond (Nat.beq (Nat.add 1 lo) hi) (lamUp lo)
          (match fuel with
          | 0 => 0
          | fuel + 1 =>
              let mid := Nat.div (Nat.add lo hi) 2
              Nat.add (sumLamUpBin fuel lo mid) (sumLamUpBin fuel mid hi)))

theorem sumLamUpBin_zero (lo hi : Nat) :
    sumLamUpBin 0 lo hi =
      if hi ≤ lo then 0 else if lo + 1 == hi then lamUp lo else 0 := by
  conv => lhs; unfold sumLamUpBin
  simp only [cond_ble_eq, cond_beq_bool_eq]
  change (if hi ≤ lo then 0 else if (1 + lo == hi) = true then lamUp lo else 0) = _
  simp only [Nat.add_comm 1 lo]

theorem sumLamUpBin_succ (fuel lo hi : Nat) :
    sumLamUpBin (fuel + 1) lo hi =
      if hi ≤ lo then 0
      else if lo + 1 == hi then lamUp lo
      else
        let mid := (lo + hi) / 2
        sumLamUpBin fuel lo mid + sumLamUpBin fuel mid hi := by
  conv => lhs; unfold sumLamUpBin
  simp only [cond_ble_eq, cond_beq_bool_eq]
  change (if hi ≤ lo then 0 else if (1 + lo == hi) = true then lamUp lo else
    let mid := (lo + hi) / 2
    sumLamUpBin fuel lo mid + sumLamUpBin fuel mid hi) = _
  simp only [Nat.add_comm 1 lo]

/-- Unrolled power-of-two summation `sumLamUp2 lo = ∑ j ∈ [lo, lo + 2), lamUp j`. -/
@[expose] def sumLamUp2 (lo : Nat) : Nat := Nat.add (lamUp lo) (lamUp (Nat.add 1 lo))
/-- Unrolled power-of-two summation `sumLamUp4 lo = ∑ j ∈ [lo, lo + 4), lamUp j`. -/
@[expose] def sumLamUp4 (lo : Nat) : Nat := Nat.add (sumLamUp2 lo) (sumLamUp2 (Nat.add 2 lo))
/-- Unrolled power-of-two summation `sumLamUp8 lo = ∑ j ∈ [lo, lo + 8), lamUp j`. -/
@[expose] def sumLamUp8 (lo : Nat) : Nat := Nat.add (sumLamUp4 lo) (sumLamUp4 (Nat.add 4 lo))
/-- Unrolled power-of-two summation `sumLamUp16 lo = ∑ j ∈ [lo, lo + 16), lamUp j`. -/
@[expose] def sumLamUp16 (lo : Nat) : Nat := Nat.add (sumLamUp8 lo) (sumLamUp8 (Nat.add 8 lo))
/-- Unrolled power-of-two summation `sumLamUp32 lo = ∑ j ∈ [lo, lo + 32), lamUp j`. -/
@[expose] def sumLamUp32 (lo : Nat) : Nat := Nat.add (sumLamUp16 lo) (sumLamUp16 (Nat.add 16 lo))
/-- Unrolled power-of-two summation `sumLamUp64 lo = ∑ j ∈ [lo, lo + 64), lamUp j`. -/
@[expose] def sumLamUp64 (lo : Nat) : Nat := Nat.add (sumLamUp32 lo) (sumLamUp32 (Nat.add 32 lo))

/-- Fast block summation of `lamUp` on $[\mathrm{lo}, \mathrm{lo} + \mathrm{len})$. -/
@[expose] def sumLamUpFast (lo len : Nat) : Nat :=
  cond (Nat.beq len 64) (sumLamUp64 lo)
    (cond (Nat.beq len 32) (sumLamUp32 lo)
      (cond (Nat.beq len 16) (sumLamUp16 lo)
        (cond (Nat.beq len 8) (sumLamUp8 lo)
          (cond (Nat.beq len 4) (sumLamUp4 lo)
            (cond (Nat.beq len 2) (sumLamUp2 lo)
              (cond (Nat.beq len 1) (lamUp lo)
                (sumLamUpBin 7 lo (Nat.add lo len))))))))

theorem sumLamUpFast_def (lo len : Nat) :
    sumLamUpFast lo len =
      if len = 64 then sumLamUp64 lo
      else if len = 32 then sumLamUp32 lo
      else if len = 16 then sumLamUp16 lo
      else if len = 8 then sumLamUp8 lo
      else if len = 4 then sumLamUp4 lo
      else if len = 2 then sumLamUp2 lo
      else if len = 1 then lamUp lo
      else sumLamUpBin 7 lo (lo + len) := by
  unfold sumLamUpFast
  simp only [cond_beq_eq]
  rfl

/-- Single coarse interval check for $\psi(x)$ against the Rosser--Schoenfeld bound. -/
@[expose] def checkCoarseStep (step kBase lo acc : Nat) : Option Nat :=
  let k := Nat.add kBase (Nat.mul lo step)
  let acc' := Nat.add acc (sumLamUpFast k step)
  cond (Nat.blt acc' (Nat.mul 1038830000 k))
    (cond (Nat.ble acc' (Nat.mul 1016240000 k))
      (some acc')
      (let d := Nat.sub acc' (Nat.mul 1016240000 k)
       cond (Nat.ble (Nat.mul d d) (Nat.mul 2034046439999999999 k))
         (some acc')
         none))
    none

theorem checkCoarseStep_def (step kBase lo acc : Nat) :
    checkCoarseStep step kBase lo acc =
      let k := kBase + lo * step
      let acc' := acc + sumLamUpFast k step
      if acc' < 1038830000 * k &&
          (acc' ≤ 1016240000 * k ||
            (acc' - 1016240000 * k) ^ 2 ≤ 2034046439999999999 * k) then
        some acc'
      else
        none := by
  unfold checkCoarseStep
  simp only [cond_blt_eq, cond_ble_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  change (if acc + sumLamUpFast (kBase + lo * step) step <
      1038830000 * (kBase + lo * step) then
    if acc + sumLamUpFast (kBase + lo * step) step ≤
        1016240000 * (kBase + lo * step) then
      some (acc + sumLamUpFast (kBase + lo * step) step)
    else
      if (acc + sumLamUpFast (kBase + lo * step) step -
          1016240000 * (kBase + lo * step)) *
          (acc + sumLamUpFast (kBase + lo * step) step -
          1016240000 * (kBase + lo * step)) ≤
          2034046439999999999 * (kBase + lo * step) then
        some (acc + sumLamUpFast (kBase + lo * step) step)
      else none
    else none) = _
  simp only [← Nat.pow_two]
  by_cases h1 : acc + sumLamUpFast (kBase + lo * step) step <
      1038830000 * (kBase + lo * step)
  · simp only [h1, ite_true, true_and]
    by_cases h2 : acc + sumLamUpFast (kBase + lo * step) step ≤
        1016240000 * (kBase + lo * step)
    · simp [h2]
    · simp [h2]
  · simp [h1]

/-- Binary subdivision verifier for a coarse interval of `n` sub-blocks of width `step`. -/
@[expose] def checkCoarseBin (step kBase : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | fuel, lo, hi, acc =>
      cond (Nat.ble hi lo) (some acc)
        (cond (Nat.beq (Nat.add 1 lo) hi) (checkCoarseStep step kBase lo acc)
          (match fuel with
          | 0 => none
          | fuel + 1 =>
              let mid := Nat.div (Nat.add lo hi) 2
              match checkCoarseBin step kBase fuel lo mid acc with
              | none => none
              | some accMid => checkCoarseBin step kBase fuel mid hi accMid))

theorem checkCoarseBin_zero (step kBase lo hi acc : Nat) :
    checkCoarseBin step kBase 0 lo hi acc =
      if hi ≤ lo then some acc
      else if lo + 1 == hi then checkCoarseStep step kBase lo acc
      else none := by
  conv => lhs; unfold checkCoarseBin
  simp only [cond_ble_eq, cond_beq_bool_eq]
  change (if hi ≤ lo then some acc
    else if (1 + lo == hi) = true then checkCoarseStep step kBase lo acc else none) = _
  simp only [Nat.add_comm 1 lo]

theorem checkCoarseBin_succ (step kBase fuel lo hi acc : Nat) :
    checkCoarseBin step kBase (fuel + 1) lo hi acc =
      if hi ≤ lo then some acc
      else if lo + 1 == hi then checkCoarseStep step kBase lo acc
      else
        let mid := (lo + hi) / 2
        match checkCoarseBin step kBase fuel lo mid acc with
        | none => none
        | some accMid => checkCoarseBin step kBase fuel mid hi accMid := by
  conv => lhs; unfold checkCoarseBin
  simp only [cond_ble_eq, cond_beq_bool_eq]
  change (if hi ≤ lo then some acc
    else if (1 + lo == hi) = true then checkCoarseStep step kBase lo acc else
      let mid := (lo + hi) / 2
      match checkCoarseBin step kBase fuel lo mid acc with
      | none => none
      | some accMid => checkCoarseBin step kBase fuel mid hi accMid) = _
  simp only [Nat.add_comm 1 lo]

/-- Top-level coarse interval verifier on `n` blocks of width `step` starting at `kBase`. -/
@[expose] def checkCoarse (n step kBase acc₀ : Nat) : Option Nat :=
  checkCoarseBin step kBase 7 0 n acc₀

theorem checkCoarse_def (n step kBase acc₀ : Nat) :
    checkCoarse n step kBase acc₀ = checkCoarseBin step kBase 7 0 n acc₀ := rfl

/-- A 5-tuple `(n, step, kStart, aStart, aEnd)` encoding one verified $\psi(x)$ block. -/
abbrev Row5 := Nat × Nat × Nat × Nat × Nat

/-- Contiguous segment verifier checking all rows and accumulator transitions from `(k₀, acc₀)`
to `(k₁, acc₁)`. -/
@[expose] def checkSeg (k₀ acc₀ k₁ acc₁ : Nat) : List Row5 → Bool
  | [] =>
    cond (Nat.beq k₀ k₁)
      (cond (Nat.beq acc₀ acc₁) (Nat.ble k₁ 458752) false)
      false
  | (n, step, kStart, aStart, aEnd) :: rest =>
    cond (Nat.beq kStart k₀)
      (cond (Nat.beq aStart acc₀)
        (cond (Nat.ble 1 step)
          (cond (Nat.ble step 128)
            (cond (Nat.ble n 128)
              (match checkCoarse n step kStart aStart with
              | none => false
              | some v =>
                cond (Nat.beq v aEnd)
                  (checkSeg (Nat.add k₀ (Nat.mul n step)) aEnd k₁ acc₁ rest) false)
              false)
            false)
          false)
        false)
      false

@[simp]
theorem checkSeg_nil (k₀ acc₀ k₁ acc₁ : Nat) :
    checkSeg k₀ acc₀ k₁ acc₁ [] = ((k₀ == k₁) && (acc₀ == acc₁) && (k₁ ≤ 458752)) := by
  conv => lhs; unfold checkSeg
  simp only [cond_beq_bool_eq]
  by_cases h1 : (k₀ == k₁) = true <;> by_cases h2 : (acc₀ == acc₁) = true <;>
    by_cases h3 : k₁ ≤ 458752 <;> simp [h1, h2, h3]
  first | exact Nat.ble_eq.mpr h3 | exact Bool.eq_false_iff.mpr fun hc => h3 (Nat.ble_eq.mp hc)

theorem checkSeg_cons (k₀ acc₀ k₁ acc₁ n step kStart aStart aEnd : Nat) (rest : List Row5) :
    checkSeg k₀ acc₀ k₁ acc₁ ((n, step, kStart, aStart, aEnd) :: rest) =
      ((kStart == k₀) && (aStart == acc₀) &&
        (1 ≤ step) && (step ≤ 128) && (n ≤ 128) &&
        (checkCoarse n step kStart aStart == some aEnd) &&
        checkSeg (k₀ + n * step) aEnd k₁ acc₁ rest) := by
  conv => lhs; unfold checkSeg
  simp only [cond_beq_bool_eq, cond_ble_eq]
  by_cases h1 : (kStart == k₀) = true <;> by_cases h2 : (aStart == acc₀) = true <;>
    by_cases h3 : 1 ≤ step <;> by_cases h4 : step ≤ 128 <;> by_cases h5 : n ≤ 128 <;>
    simp [h1, h2, h3, h4, h5]
  cases hc : checkCoarse n step kStart aStart <;> simp
  rename_i v
  by_cases hv : v = aEnd <;> simp [hv] <;> rfl

/-- Concatenates two contiguous `checkSeg`-certified table segments at a matching checkpoint. -/
theorem checkSeg_append :
    ∀ (tbl₁ tbl₂ : List Row5) (k₀ acc₀ kMid accMid k₁ acc₁ : Nat),
      checkSeg k₀ acc₀ kMid accMid tbl₁ = true →
      checkSeg kMid accMid k₁ acc₁ tbl₂ = true →
      checkSeg k₀ acc₀ k₁ acc₁ (tbl₁ ++ tbl₂) = true
  | [], tbl₂, k₀, acc₀, kMid, accMid, k₁, acc₁, h1, h2 => by
      rw [checkSeg_nil] at h1
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      rcases h1 with ⟨⟨rfl, rfl⟩, _⟩
      exact h2
  | (n, step, kStart, aStart, aEnd) :: rest, tbl₂, k₀, acc₀, kMid, accMid, k₁, acc₁, h1, h2 => by
      rw [List.cons_append, checkSeg_cons]
      rw [checkSeg_cons] at h1
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h1 ⊢
      rcases h1 with ⟨hk, ha, hs1, hs2, hn, hc, hrest⟩
      exact ⟨hk, ha, hs1, hs2, hn, hc,
        checkSeg_append rest tbl₂ (k₀ + n * step) aEnd kMid accMid k₁ acc₁ hrest h2⟩

end Papers.arxiv_2609_29878

end
