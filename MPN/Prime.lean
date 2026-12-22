/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MPN.NatGcd

/-!
# Primality tests

`GNat.probabPrime n reps` is GMP's `mpz_probab_prime_p`: `2` when `n` is prime for sure, `1` when
it is probably prime and `0` when it is composite, by the same tests as GMP 6.3:

* trial division up to `1000000`, where the answer is exact (`trialPrime_iff`);
* trial division by the odd numbers below the bit length of `n`, and below `54`;
* the Baillie–PSW test: a strong probable prime test to base `2` (Miller–Rabin), then a strong
  Lucas probable prime test with Selfridge's parameters `P = 1`, `Q = (1 - D) / 4`, `D` the first
  of `5, -7, 9, -11, …` with Jacobi symbol `(D/n) = -1` (after a check that `n` is not a square);
* below `35 · 2⁴⁶`, where the Baillie–PSW test is known to have no false positives, `2`, and above,
  `reps - 24` more strong probable prime tests, to the bases `3, 5, 7, …` (GMP uses random bases).

`probabPrime_eq` proves that the fast version on `GNat` computes the reference `Prime.probabPrime`,
which states each test plainly on `Nat` and `Int`: `Prime.isSPRP` with powers, `Prime.isSLPRP` with
the Lucas sequences defined by their recurrence, and the Jacobi symbol by its textbook algorithm
(`Prime.jacobi`). That a composite verdict of the Miller–Rabin and Lucas tests means a composite
number, which needs Fermat's little theorem and quadratic reciprocity, is not proved.
-/

namespace MPN.Prime

/-! ## Reference definitions -/

/-- `n` is prime: at least `2`, and divisible only by `1` and itself. -/
public def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

/-- Whether no `d' ≥ d` with `d' * d' ≤ n` divides `n`. -/
public def noDivFrom (n d : Nat) : Bool :=
  if h : d * d ≤ n ∧ 0 < d then n % d != 0 && noDivFrom n (d + 1) else true
termination_by n + 1 - d
decreasing_by have := Nat.le_mul_self d; lia

/-- Primality by trial division. -/
public def trialPrime (n : Nat) : Bool := 2 ≤ n && noDivFrom n 2

/-- The exponent of `2` in `n`, and `0` for `0`. -/
public def twoAdic (n : Nat) : Nat :=
  if h : n ≠ 0 ∧ n % 2 = 0 then twoAdic (n / 2) + 1 else 0
termination_by n
decreasing_by lia

/-- Whether `n` is a strong probable prime to base `a` (Miller–Rabin), for odd `n`:
`n - 1 = d 2ˢ` with `d` odd, and `aᵈ ≡ 1` or `a^(d 2ʳ) ≡ -1 (mod n)` for some `r < s`. -/
public def isSPRP (n a : Nat) : Bool :=
  let s := twoAdic (n - 1)
  let d := (n - 1) / 2 ^ s
  a ^ d % n == 1 || (List.range s).any fun r => a ^ (d * 2 ^ r) % n == n - 1

/-- The Lucas sequences `(Uₖ, Vₖ)` of `P` and `Q`: `U₀ = 0`, `U₁ = 1`, `V₀ = 2`, `V₁ = P`, and
`Xₖ₊₂ = P Xₖ₊₁ - Q Xₖ`. -/
public def lucas (P Q : Int) : Nat → Int × Int
  | 0 => (0, 2)
  | 1 => (1, P)
  | k + 2 => (P * (lucas P Q (k + 1)).1 - Q * (lucas P Q k).1,
      P * (lucas P Q (k + 1)).2 - Q * (lucas P Q k).2)

/-- Whether `n` is a strong Lucas probable prime for `P = 1` and `Q = (1 - D) / 4`, for odd `n`:
`n + 1 = d 2ˢ` with `d` odd, and `U_d ≡ 0` or `V_(d 2ʳ) ≡ 0 (mod n)` for some `r < s`. -/
public def isSLPRP (n : Nat) (D : Int) : Bool :=
  let Q := (1 - D) / 4
  let s := twoAdic (n + 1)
  let d := (n + 1) / 2 ^ s
  (lucas 1 Q d).1 % n == 0 || (List.range s).any fun r => (lucas 1 Q (d * 2 ^ r)).2 % n == 0

/-- The Jacobi symbol `(a/n)` for odd `n`, by its textbook algorithm: reduce `a` mod `n`, take out
the factors `2` (`(2/n) = -1` iff `n ≡ 3, 5 (mod 8)`), and swap by quadratic reciprocity. -/
public def jacobi (a n : Nat) : Int :=
  if _h : n ≤ 1 then 1
  else if _h' : a % n = 0 then 0
  else
    let t := twoAdic (a % n)
    let b := a % n / 2 ^ t
    let s : Int := if t % 2 = 1 ∧ (n % 8 = 3 ∨ n % 8 = 5) then -1 else 1
    let s := if b % 4 = 3 ∧ n % 4 = 3 then -s else s
    s * jacobi (n % b) b
termination_by n
decreasing_by
  have : b ≤ a % n := Nat.div_le_self _ _
  have : a % n < n := Nat.mod_lt _ (by lia)
  lia

/-- The Jacobi symbol `(D/n)`, for an integer `D`: `(-1/n) = -1` iff `n ≡ 3 (mod 4)`. -/
public def jacobiInt (D : Int) (n : Nat) : Int :=
  if D < 0 then (if n % 4 = 3 then -jacobi D.natAbs n else jacobi D.natAbs n)
  else jacobi D.natAbs n

/-- Selfridge's sequence `5, -7, 9, -11, …`. -/
public def selfridgeD (k : Nat) : Int :=
  if k % 2 = 0 then (2 * k + 5 : Nat) else -((2 * k + 5 : Nat) : Int)

/-- The outcome of the search for Selfridge's `D`. -/
public inductive LucasD where
  /-- `(D/n) = -1`. -/
  | found (D : Int)
  /-- `(D/n) = 0`: `n` shares a factor with `D`. -/
  | composite
  /-- No `D` within the search. -/
  | giveUp

/-- The first `D` of Selfridge's sequence from its `k`-th term with `(D/n) ≠ 1`, within `fuel`
terms. -/
public def selfridge (n : Nat) : Nat → Nat → LucasD
  | _, 0 => .giveUp
  | k, fuel + 1 =>
    let j := jacobiInt (selfridgeD k) n
    if j = -1 then .found (selfridgeD k) else if j = 0 then .composite else selfridge n (k + 1) fuel

/-- Whether an odd `q' ≥ q`, below `b`, divides `n`, for odd `q`. -/
public def hasOddDivisor (n b q : Nat) : Bool :=
  if q < b then n % q == 0 || hasOddDivisor n b (q + 2) else false
termination_by b - q

/-- `mpz_probab_prime_p` on `n ≥ 0`: `2` prime, `1` probably prime, `0` composite. -/
public def probabPrime (n reps : Nat) : Nat :=
  if n ≤ 1000000 then (if trialPrime n then 2 else 0)
  else if n % 2 = 0 then 0
  else if hasOddDivisor n (max 54 (n.log2 + 1)) 3 then 0
  else if !isSPRP n 2 then 0
  else if n.sqrt * n.sqrt == n then 0
  else
    let rest := if n < 35 * 2 ^ 46 then 2
      else if (List.range (reps - 24)).all fun j => isSPRP n (2 * j + 3) then 1 else 0
    match selfridge n 0 1000 with
    | .composite => 0
    | .found D => if isSLPRP n D then rest else 0
    | .giveUp => rest

/-! ## Trial division -/

theorem noDivFrom_spec (n d : Nat) (hd : 0 < d) :
    noDivFrom n d = true ↔ ∀ m, d ≤ m → 0 < m → m * m ≤ n → n % m ≠ 0 := by
  induction d using noDivFrom.induct n with
  | case1 d h ih =>
    rw [noDivFrom, dite_eq_left h, Bool.and_eq_true, bne_iff_ne, ih (by lia)]
    constructor
    · intro ⟨h₁, h₂⟩ m hm hm0 hmn
      rcases Nat.lt_or_ge d m with hlt | hge
      · exact h₂ m hlt hm0 hmn
      · rwa [show m = d by lia]
    · intro H
      exact ⟨H d (Nat.le_refl _) h.2 h.1, fun m hm => H m (by lia)⟩
  | case2 d h =>
    rw [noDivFrom, dite_eq_right h]
    simp only [true_iff]
    intro m hm hm0 hmn _
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    exact h ⟨by lia, hd⟩

/-- Trial division decides primality. -/
public theorem trialPrime_iff (n : Nat) : trialPrime n = true ↔ IsPrime n := by
  rw [trialPrime, Bool.and_eq_true, decide_eq_true_iff, noDivFrom_spec _ _ (by decide)]
  constructor
  · intro ⟨h2, H⟩
    refine ⟨h2, fun d hd => ?_⟩
    obtain ⟨e, he⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; lia)
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; lia)
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    by_cases he1 : e = 1
    · right; rw [he, he1, Nat.mul_one]
    exfalso
    rcases Nat.le_total d e with hle | hle
    · exact H d (by lia) hd0 (he ▸ Nat.mul_le_mul_left _ hle) (by rw [he, Nat.mul_mod_right])
    · exact H e (by lia) he0 (he ▸ Nat.mul_le_mul_right _ hle) (by rw [he, Nat.mul_mod_left])
  · intro ⟨h2, H⟩
    refine ⟨h2, fun m hm _ hmn hz => ?_⟩
    rcases H m (Nat.dvd_of_mod_eq_zero hz) with h | h
    · lia
    · subst h
      have : m * m ≤ m * 1 := by rw [Nat.mul_one]; exact hmn
      have := Nat.le_of_mul_le_mul_left this (by lia)
      lia

/-! ## Lucas sequences -/

section Lucas
variable (P Q : Int)

@[simp] theorem lucas_zero : lucas P Q 0 = (0, 2) := rfl
@[simp] theorem lucas_one : lucas P Q 1 = (1, P) := rfl
theorem lucas_fst_add_two (k : Nat) :
    (lucas P Q (k + 2)).1 = P * (lucas P Q (k + 1)).1 - Q * (lucas P Q k).1 := rfl
theorem lucas_snd_add_two (k : Nat) :
    (lucas P Q (k + 2)).2 = P * (lucas P Q (k + 1)).2 - Q * (lucas P Q k).2 := rfl

/-- One step: `2Uₖ₊₁ = P Uₖ + Vₖ` and `2Vₖ₊₁ = D Uₖ + P Vₖ`, with `D = P² - 4Q`. -/
theorem lucas_succ (k : Nat) :
    2 * (lucas P Q (k + 1)).1 = P * (lucas P Q k).1 + (lucas P Q k).2 ∧
      2 * (lucas P Q (k + 1)).2 = (P * P - 4 * Q) * (lucas P Q k).1 + P * (lucas P Q k).2 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k, ih with
    | 0, _ => simp; grind
    | 1, _ =>
      show 2 * (P * 1 - Q * 0) = P * 1 + P ∧ 2 * (P * P - Q * 2) = (P * P - 4 * Q) * 1 + P * P
      constructor <;> grind
    | k + 2, ih =>
      obtain ⟨a₁, b₁⟩ := ih (k + 1) (by lia)
      obtain ⟨a₀, b₀⟩ := ih k (by lia)
      simp only [lucas_fst_add_two, lucas_snd_add_two] at a₁ b₁ ⊢
      generalize (lucas P Q k).1 = u₀ at *
      generalize (lucas P Q k).2 = v₀ at *
      generalize (lucas P Q (k + 1)).1 = u₁ at *
      generalize (lucas P Q (k + 1)).2 = v₁ at *
      constructor <;> grind

/-- `Vₖ² - D Uₖ² = 4Qᵏ`. -/
theorem lucas_norm (k : Nat) :
    (lucas P Q k).2 * (lucas P Q k).2 - (P * P - 4 * Q) * ((lucas P Q k).1 * (lucas P Q k).1) =
      4 * Q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, b⟩ := lucas_succ P Q k
    have h4 : (4 : Int) * ((lucas P Q (k + 1)).2 * (lucas P Q (k + 1)).2 -
        (P * P - 4 * Q) * ((lucas P Q (k + 1)).1 * (lucas P Q (k + 1)).1)) =
        (2 * (lucas P Q (k + 1)).2) * (2 * (lucas P Q (k + 1)).2) -
          (P * P - 4 * Q) * ((2 * (lucas P Q (k + 1)).1) * (2 * (lucas P Q (k + 1)).1)) := by
      grind
    rw [a, b] at h4
    generalize (lucas P Q (k + 1)).1 = u' at h4
    generalize (lucas P Q (k + 1)).2 = v' at h4
    generalize hu : (lucas P Q k).1 = u at h4 ih
    generalize hv : (lucas P Q k).2 = v at h4 ih
    have e : ((P * P - 4 * Q) * u + P * v) * ((P * P - 4 * Q) * u + P * v) -
        (P * P - 4 * Q) * ((P * u + v) * (P * u + v)) =
        4 * Q * (v * v - (P * P - 4 * Q) * (u * u)) := by grind
    rw [e, ih] at h4
    rw [Int.pow_succ]
    have : (4 : Int) * (v' * v' - (P * P - 4 * Q) * (u' * u')) = 4 * (4 * (Q ^ k * Q)) := by
      rw [h4]; grind
    exact Int.eq_of_mul_eq_mul_left (show (4 : Int) ≠ 0 by decide) this

/-- `2Uₘ₊ₙ = Uₘ Vₙ + Uₙ Vₘ` and `2Vₘ₊ₙ = Vₘ Vₙ + D Uₘ Uₙ`. -/
theorem lucas_add (m n : Nat) :
    2 * (lucas P Q (m + n)).1 = (lucas P Q m).1 * (lucas P Q n).2 +
        (lucas P Q n).1 * (lucas P Q m).2 ∧
      2 * (lucas P Q (m + n)).2 = (lucas P Q m).2 * (lucas P Q n).2 +
        (P * P - 4 * Q) * ((lucas P Q m).1 * (lucas P Q n).1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n, ih with
    | 0, _ => simp; grind
    | 1, _ =>
      obtain ⟨a, b⟩ := lucas_succ P Q m
      simp only [lucas_one]
      rw [a, b]; grind
    | n + 2, ih =>
      obtain ⟨a₁, b₁⟩ := ih (n + 1) (by lia)
      obtain ⟨a₀, b₀⟩ := ih n (by lia)
      rw [show m + (n + 2) = (m + n) + 2 by lia]
      rw [show m + (n + 1) = m + n + 1 by lia] at a₁ b₁
      simp only [lucas_fst_add_two, lucas_snd_add_two]
      generalize (lucas P Q (m + n)).1 = x₀ at *
      generalize (lucas P Q (m + n)).2 = y₀ at *
      generalize (lucas P Q (m + n + 1)).1 = x₁ at *
      generalize (lucas P Q (m + n + 1)).2 = y₁ at *
      generalize (lucas P Q n).1 = u₀ at *
      generalize (lucas P Q n).2 = v₀ at *
      generalize (lucas P Q (n + 1)).1 = u₁ at *
      generalize (lucas P Q (n + 1)).2 = v₁ at *
      generalize (lucas P Q m).1 = um at *
      generalize (lucas P Q m).2 = vm at *
      constructor <;> grind

/-- Doubling: `U₂ₖ = Uₖ Vₖ` and `V₂ₖ = Vₖ² - 2Qᵏ`. -/
theorem lucas_double (k : Nat) :
    (lucas P Q (2 * k)).1 = (lucas P Q k).1 * (lucas P Q k).2 ∧
      (lucas P Q (2 * k)).2 = (lucas P Q k).2 * (lucas P Q k).2 - 2 * Q ^ k := by
  obtain ⟨a, b⟩ := lucas_add P Q k k
  have hn := lucas_norm P Q k
  rw [show k + k = 2 * k by lia] at a b
  constructor
  · apply Int.eq_of_mul_eq_mul_left (show (2 : Int) ≠ 0 by decide)
    rw [a]; grind
  · apply Int.eq_of_mul_eq_mul_left (show (2 : Int) ≠ 0 by decide)
    rw [b]
    have : (lucas P Q k).2 * (lucas P Q k).2 + (P * P - 4 * Q) * ((lucas P Q k).1 * (lucas P Q k).1) =
        2 * ((lucas P Q k).2 * (lucas P Q k).2) -
          ((lucas P Q k).2 * (lucas P Q k).2 - (P * P - 4 * Q) * ((lucas P Q k).1 * (lucas P Q k).1))
        := by grind
    rw [this, hn]; grind

end Lucas

/-- `2 ^ twoAdic n` divides `n`. -/
theorem pow_twoAdic_dvd (n : Nat) : 2 ^ twoAdic n ∣ n := by
  induction n using twoAdic.induct with
  | case1 n h ih =>
    rw [twoAdic, dite_eq_left h, Nat.pow_succ]
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, by lia⟩
  | case2 n h =>
    rw [twoAdic, dite_eq_right h, Nat.pow_zero]
    exact Nat.one_dvd _

/-! ## Congruences -/

theorem cong_iff (N x y : Int) : x % N = y % N ↔ ∃ c, x = y + N * c := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Int.dvd_iff_emod_eq_zero.2 (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h)
    exact ⟨c, by lia⟩
  · rintro ⟨c, rfl⟩
    rw [Int.add_mul_emod_self_left]

/-- `Nat` residues: `(x : Int) = X % N`, for `x < N`. -/
theorem nat_eq_emod {N x : Nat} {X : Int} (hx : x < N) (h : (x : Int) % N = X % N) :
    (x : Int) = X % N := by
  rw [← h, Int.emod_eq_of_lt (by lia) (by lia)]

/-- Halving modulo an odd `N`: `2h ≡ 2y` gives `h ≡ y`. -/
theorem cancel_two {N : Nat} (hN : N % 2 = 1) {h y : Int} (H : (2 * h) % N = (2 * y) % N) :
    h % N = y % N := by
  rw [cong_iff] at H ⊢
  obtain ⟨c, hc⟩ := H
  obtain ⟨m, hm⟩ : ∃ m : Nat, N + 1 = 2 * m := ⟨(N + 1) / 2, by lia⟩
  refine ⟨m * c - (h - y), ?_⟩
  have hm' : (N : Int) + 1 = 2 * m := by exact_mod_cast hm
  have : h = 2 * m * h - (N + 1) * h + h := by grind
  grind

end MPN.Prime

namespace MPN.GNat

open Prime

variable {A : Type} [C : NatLimbs A] [G : GcdLimbs A]

/-! ## Strong probable primes -/

/-- From `x`, whether `x` or one of its `k - 1` next squares mod `n` is `n - 1`. -/
@[specialize] public def sprpLoop (n nm1 : GNat A) : GNat A → Nat → Bool
  | _, 0 => false
  | x, k + 1 => x == nm1 || sprpLoop n nm1 (x * x % n) k

/-- `isSPRP N a`, for `N = n.toNat`, with modular powers on `GNat`. -/
@[specialize] public def sprp (n : GNat A) (N a : Nat) : Bool :=
  let s := twoAdic (N - 1)
  let d := (N - 1) >>> s
  let x := powMod (ofNat a) d n
  x == ofNat 1 || sprpLoop n (n - ofNat 1) x s

omit G in
theorem beq_iff_toNat (x y : GNat A) : (x == y) = (x.toNat == y.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, toNat_inj]

omit G in
theorem sprpLoop_eq (n : GNat A) (a d : Nat) :
    ∀ k r (x : GNat A), x.toNat = a ^ (d * 2 ^ r) % n.toNat →
      sprpLoop n (n - ofNat 1) x k =
        (List.range k).any fun j => a ^ (d * 2 ^ (r + j)) % n.toNat == n.toNat - 1 := by
  intro k
  induction k with
  | zero => intro r x _; rfl
  | succ k ih =>
    intro r x hx
    rw [sprpLoop, List.range_succ_eq_map, List.any_cons, List.any_map, beq_iff_toNat, hx,
      toNat_hSub, toNat_ofNat, Nat.add_zero]
    congr 1
    rw [ih (r + 1) _ (by rw [toNat_hMod, toNat_hMul, hx, ← Nat.mul_mod, ← Nat.pow_add,
      Nat.pow_succ, Nat.mul_two, Nat.mul_add])]
    congr 1
    funext j
    simp only [Function.comp, Nat.succ_eq_add_one, show r + (j + 1) = r + 1 + j by lia]

public theorem sprp_eq (n : GNat A) (a : Nat) (hn : 1 < n.toNat) :
    sprp n n.toNat a = isSPRP n.toNat a := by
  have hn0 : 0 < n.toNat := by lia
  unfold sprp isSPRP
  dsimp only
  rw [Nat.shiftRight_eq_div_pow, beq_iff_toNat,
    toNat_powMod _ _ _ hn0, toNat_ofNat, toNat_ofNat]
  congr 1
  rw [sprpLoop_eq n a _ _ 0 _ (by rw [toNat_powMod _ _ _ hn0, toNat_ofNat, Nat.pow_zero,
    Nat.mul_one])]
  simp only [Nat.zero_add]

/-! ## Strong Lucas probable primes -/

/-- `z mod n` as a `GNat`, for an integer `z`. -/
@[specialize] public def intMod (n : GNat A) (z : Int) : GNat A :=
  if 0 ≤ z then ofNat z.toNat % n else (n - ofNat z.natAbs % n) % n

omit G in
theorem toNat_intMod (n : GNat A) (z : Int) (hn : 0 < n.toNat) :
    ((intMod n z).toNat : Int) = z % n.toNat := by
  unfold intMod
  split
  · rw [toNat_hMod, toNat_ofNat, Int.natCast_emod, Int.toNat_of_nonneg (by lia)]
  · rename_i h
    rw [toNat_hMod, toNat_hSub, toNat_hMod, toNat_ofNat, Int.natCast_emod,
      Int.natCast_sub (Nat.le_of_lt (Nat.mod_lt _ hn)), Int.natCast_emod, cong_iff]
    have hz : z = -(z.natAbs : Int) := by lia
    have e := Int.emod_add_mul_ediv (z.natAbs : Int) (n.toNat : Int)
    refine ⟨1 + (z.natAbs : Int) / n.toNat, ?_⟩
    rw [Int.mul_add, Int.mul_one]
    lia

/-- Half modulo an odd `n`, of `x < n`. -/
@[specialize] public def half (n x : GNat A) : GNat A :=
  if (x.land (ofNat 1)).isZero then shiftRight x 1 else shiftRight (x + n) 1

omit G in
theorem half_spec (n x : GNat A) (hn : n.toNat % 2 = 1) (hx : x.toNat < n.toNat) :
    (half n x).toNat < n.toNat ∧ 2 * (half n x).toNat % n.toNat = x.toNat % n.toNat := by
  unfold half
  split
  · rename_i h
    rw [isZero_iff, toNat_land, toNat_ofNat, Nat.and_one_is_mod] at h
    rw [toNat_shiftRight, Nat.pow_one]
    constructor
    · lia
    · congr 1; lia
  · rename_i h
    rw [isZero_iff, toNat_land, toNat_ofNat, Nat.and_one_is_mod] at h
    rw [toNat_shiftRight, Nat.pow_one, toNat_hAdd]
    constructor
    · lia
    · rw [show 2 * ((x.toNat + n.toNat) / 2) = x.toNat + n.toNat by lia, Nat.add_mod_right]

/-- Doubling: `(U₂ₖ, V₂ₖ, Q²ᵏ)` from `(Uₖ, Vₖ, Qᵏ)`, mod `n`. -/
@[specialize] public def lucasDbl (n : GNat A) (st : GNat A × GNat A × GNat A) :
    GNat A × GNat A × GNat A :=
  (st.1 * st.2.1 % n, (st.2.1 * st.2.1 + ofNat 2 * (n - st.2.2)) % n, st.2.2 * st.2.2 % n)

/-- Increment, for `P = 1`: `(Uₖ₊₁, Vₖ₊₁, Qᵏ⁺¹)` from `(Uₖ, Vₖ, Qᵏ)`, mod `n`. -/
@[specialize] public def lucasInc (n Dn Qn : GNat A) (st : GNat A × GNat A × GNat A) :
    GNat A × GNat A × GNat A :=
  (half n ((st.1 + st.2.1) % n), half n ((Dn * st.1 + st.2.1) % n), st.2.2 * Qn % n)

/-- The ladder over the bits of `d` below bit `i`. -/
@[specialize] public def lucasLadder (n Dn Qn : GNat A) (d : Nat) :
    Nat → GNat A × GNat A × GNat A → GNat A × GNat A × GNat A
  | 0, st => st
  | i + 1, st =>
    let st := lucasDbl n st
    lucasLadder n Dn Qn d i (if d.testBit i then lucasInc n Dn Qn st else st)

/-- From `(V, Qᵏ)`, whether `V` or one of the `k - 1` next `V₂ⱼ` is `0` mod `n`. -/
@[specialize] public def lucasVLoop (n : GNat A) : GNat A → GNat A → Nat → Bool
  | _, _, 0 => false
  | v, q, k + 1 => v.isZero || lucasVLoop n ((v * v + ofNat 2 * (n - q)) % n) (q * q % n) k

/-- `isSLPRP N D`, for `N = n.toNat`, with the ladder on `GNat`. -/
@[specialize] public def slprp (n : GNat A) (N : Nat) (D : Int) : Bool :=
  let Q := (1 - D) / 4
  let Qn := intMod n Q
  let Dn := intMod n (1 - 4 * Q)
  let s := twoAdic (N + 1)
  let d := (N + 1) >>> s
  let st := lucasLadder n Dn Qn d d.log2 (ofNat 1, ofNat 1, Qn)
  st.1.isZero || lucasVLoop n st.2.1 st.2.2 s

/-- The ladder's state is `(Uₖ, Vₖ, Qᵏ)` mod `N`, reduced. -/
def LRel (N : Nat) (Q : Int) (k : Nat) (st : GNat A × GNat A × GNat A) : Prop :=
  (st.1.toNat : Int) = (lucas 1 Q k).1 % N ∧ (st.2.1.toNat : Int) = (lucas 1 Q k).2 % N ∧
    (st.2.2.toNat : Int) = Q ^ k % N ∧ st.1.toNat < N ∧ st.2.1.toNat < N ∧ st.2.2.toNat < N

omit G in
theorem lrel_dbl (n : GNat A) (Q : Int) (k : Nat) (st : GNat A × GNat A × GNat A)
    (hn : 0 < n.toNat) (h : LRel n.toNat Q k st) : LRel n.toNat Q (2 * k) (lucasDbl n st) := by
  obtain ⟨hu, hv, hq, lu, lv, lq⟩ := h
  obtain ⟨dU, dV⟩ := lucas_double 1 Q k
  simp only [LRel, lucasDbl, toNat_hMod, toNat_hMul, toNat_hAdd, toNat_hSub, toNat_ofNat]
  refine ⟨?_, ?_, ?_, Nat.mod_lt _ hn, Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩
  · rw [Int.natCast_emod, Int.natCast_mul, dU, Int.mul_emod, hu, hv, Int.emod_emod_of_dvd _
      (Int.dvd_refl _), Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.mul_emod]
  · rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
      Int.natCast_sub (Nat.le_of_lt lq), dV, cong_iff]
    have hv' : (st.2.1.toNat : Int) % n.toNat = (lucas 1 Q k).2 % n.toNat := by
      rw [hv, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
    have hq' : (st.2.2.toNat : Int) % n.toNat = Q ^ k % n.toNat := by
      rw [hq, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
    rw [cong_iff] at hv' hq'
    obtain ⟨a, ha⟩ := hv'
    obtain ⟨b, hb⟩ := hq'
    refine ⟨2 * (lucas 1 Q k).2 * a + n.toNat * a * a + 2 - 2 * b, ?_⟩
    rw [ha, hb]
    generalize (lucas 1 Q k).2 = V
    generalize Q ^ k = q
    generalize (n.toNat : Int) = N
    push_cast
    grind
  · rw [Int.natCast_emod, Int.natCast_mul, Int.mul_emod, hq, Int.emod_emod_of_dvd _
      (Int.dvd_refl _), ← Int.mul_emod, ← Int.pow_add, show k + k = 2 * k by lia]

omit G in
theorem lrel_inc (n : GNat A) (Q : Int) (k : Nat) (st : GNat A × GNat A × GNat A)
    (hn : n.toNat % 2 = 1) (h : LRel n.toNat Q k st) :
    LRel n.toNat Q (k + 1) (lucasInc n (intMod n (1 - 4 * Q)) (intMod n Q) st) := by
  have hn0 : 0 < n.toNat := by lia
  obtain ⟨hu, hv, hq, lu, lv, lq⟩ := h
  obtain ⟨sU, sV⟩ := lucas_succ 1 Q k
  have hD := toNat_intMod n (1 - 4 * Q) hn0
  have hQ := toNat_intMod n Q hn0
  obtain ⟨h₁, h₂⟩ := half_spec n ((st.1 + st.2.1) % n) hn (by rw [toNat_hMod]; exact Nat.mod_lt _ hn0)
  obtain ⟨h₃, h₄⟩ := half_spec n ((intMod n (1 - 4 * Q) * st.1 + st.2.1) % n) hn
    (by rw [toNat_hMod]; exact Nat.mod_lt _ hn0)
  simp only [LRel, lucasInc]
  refine ⟨?_, ?_, ?_, h₁, h₃, by rw [toNat_hMod]; exact Nat.mod_lt _ hn0⟩
  · apply nat_eq_emod h₁
    apply cancel_two hn
    have := congrArg (fun x : Nat => (x : Int)) h₂
    simp only [toNat_hMod, toNat_hAdd] at this
    push_cast at this
    rw [this, sU, Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.add_emod, hu, hv,
      Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.emod_emod_of_dvd _ (Int.dvd_refl _),
      ← Int.add_emod, Int.one_mul]
  · apply nat_eq_emod h₃
    apply cancel_two hn
    have := congrArg (fun x : Nat => (x : Int)) h₄
    simp only [toNat_hMod, toNat_hAdd, toNat_hMul] at this
    push_cast at this
    rw [this, sV, Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.add_emod, Int.mul_emod, hD, hu, hv,
      Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.emod_emod_of_dvd _ (Int.dvd_refl _),
      Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.mul_emod, ← Int.add_emod, Int.one_mul,
      Int.one_mul]
  · rw [toNat_hMod, toNat_hMul, Int.natCast_emod, Int.natCast_mul, Int.mul_emod, hq, hQ,
      Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.emod_emod_of_dvd _ (Int.dvd_refl _),
      ← Int.mul_emod, Int.pow_succ]

/-- `d / 2ⁱ = 2 (d / 2ⁱ⁺¹) + bit i`. -/
theorem div_pow_bit (d i : Nat) :
    d / 2 ^ i = 2 * (d / 2 ^ (i + 1)) + (if d.testBit i then 1 else 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  generalize d / 2 ^ i = x
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> lia

omit G in
theorem lrel_ladder (n : GNat A) (Q : Int) (d : Nat) (hn : n.toNat % 2 = 1) :
    ∀ i st, LRel n.toNat Q (d / 2 ^ i) st →
      LRel n.toNat Q d (lucasLadder n (intMod n (1 - 4 * Q)) (intMod n Q) d i st) := by
  have hn0 : 0 < n.toNat := by lia
  intro i
  induction i with
  | zero => intro st h; simpa [lucasLadder] using h
  | succ i ih =>
    intro st h
    rw [lucasLadder]
    apply ih
    have h2 := lrel_dbl n Q _ st hn0 h
    rw [div_pow_bit d i]
    split
    · exact lrel_inc n Q _ _ hn h2
    · simpa using h2

omit G in
theorem lucasVLoop_eq (n : GNat A) (Q : Int) (d : Nat) (hn : 0 < n.toNat) :
    ∀ k r (st : GNat A × GNat A × GNat A), LRel n.toNat Q (d * 2 ^ r) st →
      lucasVLoop n st.2.1 st.2.2 k =
        (List.range k).any fun j => (lucas 1 Q (d * 2 ^ (r + j))).2 % n.toNat == 0 := by
  intro k
  induction k with
  | zero => intro r st _; rfl
  | succ k ih =>
    intro r st h
    rw [lucasVLoop, List.range_succ_eq_map, List.any_cons, List.any_map, Nat.add_zero]
    have h2 := lrel_dbl n Q _ st hn h
    rw [show 2 * (d * 2 ^ r) = d * 2 ^ (r + 1) by rw [Nat.pow_succ]; lia] at h2
    congr 1
    · rw [Bool.eq_iff_iff, isZero_iff, beq_iff_eq, ← h.2.1]; lia
    · have := ih (r + 1) _ h2
      simp only [lucasDbl] at this
      rw [this]
      congr 1
      funext j
      simp only [Function.comp, Nat.succ_eq_add_one, show r + (j + 1) = r + 1 + j by lia]

omit G in
public theorem slprp_eq (n : GNat A) (D : Int) (hn : n.toNat % 2 = 1) (hn1 : 1 < n.toNat) :
    slprp n n.toNat D = isSLPRP n.toNat D := by
  have hn0 : 0 < n.toNat := by lia
  unfold slprp isSLPRP
  dsimp only
  rw [Nat.shiftRight_eq_div_pow]
  generalize hQ : (1 - D) / 4 = Q
  generalize hd : (n.toNat + 1) / 2 ^ twoAdic (n.toNat + 1) = d
  have hd0 : d ≠ 0 := by
    rw [← hd]
    have := Nat.le_of_dvd (by lia) (pow_twoAdic_dvd (n.toNat + 1))
    exact Nat.pos_iff_ne_zero.1 (Nat.div_pos this (Nat.two_pow_pos _))
  have h1 : LRel n.toNat Q (d / 2 ^ d.log2) ((ofNat 1 : GNat A), (ofNat 1 : GNat A), intMod n Q) := by
    rw [Nat.div_eq_of_lt_le (by rw [Nat.one_mul]; exact Nat.log2_self_le hd0)
      (by rw [Nat.add_one_mul, Nat.one_mul, ← Nat.two_mul, ← Nat.pow_succ']; exact Nat.lt_log2_self)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [toNat_ofNat, lucas_one]; rw [Int.emod_eq_of_lt (by lia) (by lia)]; rfl
    · simp only [toNat_ofNat, lucas_one]; rw [Int.emod_eq_of_lt (by lia) (by lia)]; rfl
    · rw [toNat_intMod n Q hn0, Int.pow_one]
    · simp only [toNat_ofNat]; lia
    · simp only [toNat_ofNat]; lia
    · have := toNat_intMod n Q hn0
      have : Q % n.toNat < n.toNat := Int.emod_lt_of_pos _ (by lia)
      lia
  have h2 := lrel_ladder n Q d hn _ _ h1
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true]
  apply or_congr
  · rw [isZero_iff, beq_iff_eq, ← h2.1]; lia
  · rw [lucasVLoop_eq n Q d hn0 _ 0 _ (by rw [Nat.pow_zero, Nat.mul_one]; exact h2)]
    simp only [Nat.zero_add]

/-! ## The test -/

/-- Whether `n` is a square. -/
@[specialize] public def isSquare (n : GNat A) : Bool :=
  let r := sqrtNewton n
  r * r == n

omit G in
public theorem isSquare_eq (n : GNat A) : isSquare n = (n.toNat.sqrt * n.toNat.sqrt == n.toNat) := by
  rw [isSquare, beq_iff_toNat, toNat_hMul, toNat_sqrtNewton]

/-- `mpz_probab_prime_p` on `n`: `2` prime, `1` probably prime, `0` composite (see the module
documentation); `Prime.probabPrime` on `n.toNat` (`probabPrime_eq`). -/
@[specialize] public def probabPrime (n : GNat A) (reps : Nat) : Nat :=
  let N := n.toNat
  if N ≤ 1000000 then (if trialPrime N then 2 else 0)
  else if N % 2 = 0 then 0
  else if hasOddDivisor N (max 54 (N.log2 + 1)) 3 then 0
  else if !sprp n N 2 then 0
  else if isSquare n then 0
  else
    let rest := if N < 35 * 2 ^ 46 then 2
      else if (List.range (reps - 24)).all fun j => sprp n N (2 * j + 3) then 1 else 0
    match selfridge N 0 1000 with
    | .composite => 0
    | .found D => if slprp n N D then rest else 0
    | .giveUp => rest

public theorem probabPrime_eq (n : GNat A) (reps : Nat) :
    probabPrime n reps = Prime.probabPrime n.toNat reps := by
  unfold probabPrime Prime.probabPrime
  dsimp only
  by_cases h₁ : n.toNat ≤ 1000000
  · rw [ite_eq_left h₁, ite_eq_left h₁]
  rw [ite_eq_right h₁, ite_eq_right h₁]
  by_cases h₂ : n.toNat % 2 = 0
  · rw [ite_eq_left h₂, ite_eq_left h₂]
  rw [ite_eq_right h₂, ite_eq_right h₂]
  have hn1 : 1 < n.toNat := by lia
  have hodd : n.toNat % 2 = 1 := by lia
  have e₁ : ∀ a, sprp n n.toNat a = isSPRP n.toNat a := fun a => sprp_eq n a hn1
  have e₂ : ∀ D, slprp n n.toNat D = isSLPRP n.toNat D := fun D => slprp_eq n D hodd hn1
  simp only [e₁, e₂, isSquare_eq]

/-- Spec of a probable prime `r ≥ m`, the first from `m`. -/
public def IsNextFrom (reps m r : Nat) : Prop :=
  m ≤ r ∧ Prime.probabPrime r reps ≠ 0 ∧ ∀ k, m ≤ k → k < r → Prime.probabPrime k reps = 0

/-- The first `r ≥ m` with `probabPrime r reps ≠ 0`, within `fuel` numbers. -/
@[specialize] public def nextPrimeFrom (reps : Nat) (m : GNat A) : Nat → Option (GNat A)
  | 0 => none
  | fuel + 1 =>
    if probabPrime m reps ≠ 0 then some m else nextPrimeFrom reps (m + ofNat 1) fuel

public theorem nextPrimeFrom_spec (reps : Nat) :
    ∀ fuel (m r : GNat A), nextPrimeFrom reps m fuel = some r → IsNextFrom reps m.toNat r.toNat := by
  intro fuel
  induction fuel with
  | zero => intro m r h; cases h
  | succ fuel ih =>
    intro m r h
    rw [nextPrimeFrom] at h
    split at h
    · rename_i hp
      cases h
      rw [probabPrime_eq] at hp
      exact ⟨Nat.le_refl _, hp, fun k h₁ h₂ => absurd h₂ (by lia)⟩
    · rename_i hp
      obtain ⟨a, b, c⟩ := ih _ _ h
      rw [toNat_hAdd, toNat_ofNat] at a c
      rw [probabPrime_eq, Classical.not_not] at hp
      refine ⟨by lia, b, fun k h₁ h₂ => ?_⟩
      rcases Nat.lt_or_ge k (m.toNat + 1) with h | h
      · rwa [show k = m.toNat by lia]
      · exact c k h h₂

/-- `mpz_nextprime`: the first probable prime above `n`, which `nextPrime_spec` describes.
Bertrand's postulate puts a prime within the search, and `probabPrime` accepts primes. -/
@[specialize] public def nextPrime (n : GNat A) : GNat A :=
  (nextPrimeFrom 25 (n + ofNat 1) (n.toNat + 2)).getD (ofNat 0)

public theorem nextPrime_spec (n : GNat A) (h : (nextPrime n).toNat ≠ 0) :
    IsNextFrom 25 (n.toNat + 1) (nextPrime n).toNat := by
  unfold nextPrime at h ⊢
  cases hr : nextPrimeFrom 25 (n + ofNat 1) (n.toNat + 2) with
  | none => rw [hr, Option.getD_none, toNat_ofNat] at h; exact absurd rfl h
  | some r =>
    have := nextPrimeFrom_spec 25 _ _ _ hr
    rw [toNat_hAdd, toNat_ofNat] at this
    rwa [Option.getD_some]

/-- Spec of a probable prime `r ≤ m`, the first down from `m`. -/
public def IsPrevFrom (reps m r : Nat) : Prop :=
  r ≤ m ∧ Prime.probabPrime r reps ≠ 0 ∧ ∀ k, r < k → k ≤ m → Prime.probabPrime k reps = 0

/-- The first `r ≤ m` with `probabPrime r reps ≠ 0`, with its value, within `fuel` numbers. -/
@[specialize] public def prevPrimeFrom (reps : Nat) (m : GNat A) : Nat → Option (GNat A × Nat)
  | 0 => none
  | fuel + 1 =>
    let t := probabPrime m reps
    if t ≠ 0 then some (m, t)
    else if m.toNat ≤ 2 then none else prevPrimeFrom reps (m - ofNat 1) fuel

public theorem prevPrimeFrom_spec (reps : Nat) :
    ∀ fuel (m r : GNat A) t, prevPrimeFrom reps m fuel = some (r, t) →
      IsPrevFrom reps m.toNat r.toNat ∧ t = Prime.probabPrime r.toNat reps := by
  intro fuel
  induction fuel with
  | zero => intro m r t h; cases h
  | succ fuel ih =>
    intro m r t h
    rw [prevPrimeFrom] at h
    dsimp only at h
    split at h
    · rename_i hp
      cases h
      rw [probabPrime_eq] at hp ⊢
      exact ⟨⟨Nat.le_refl _, hp, fun k h₁ h₂ => absurd h₂ (by lia)⟩, rfl⟩
    · rename_i hp
      split at h
      · cases h
      · rename_i hm
        obtain ⟨⟨a, b, c⟩, d⟩ := ih _ _ _ h
        rw [toNat_hSub, toNat_ofNat] at a c
        rw [probabPrime_eq, Classical.not_not] at hp
        refine ⟨⟨by lia, b, fun k h₁ h₂ => ?_⟩, d⟩
        rcases Nat.lt_or_ge k m.toNat with h | h
        · exact c k h₁ (by lia)
        · rwa [show k = m.toNat by lia]

/-- `mpz_prevprime`: the last probable prime below `n` and its `probabPrime` value, or none
below `3`. -/
@[specialize] public def prevPrime (n : GNat A) : Option (GNat A × Nat) :=
  if n.toNat ≤ 2 then none else prevPrimeFrom 25 (n - ofNat 1) n.toNat

public theorem prevPrime_spec (n r : GNat A) (t : Nat) (h : prevPrime n = some (r, t)) :
    IsPrevFrom 25 (n.toNat - 1) r.toNat ∧ t = Prime.probabPrime r.toNat 25 := by
  unfold prevPrime at h
  split at h
  · cases h
  · have := prevPrimeFrom_spec 25 _ _ _ _ h
    rwa [toNat_hSub, toNat_ofNat] at this

end MPN.GNat
