import Target

def p16Primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

def p16FastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 8).all (fun m => decide (m < 2) || decide (n ≤ m) || n % m != 0)

theorem p16FastPrime_iff (n : ℕ) (hn : n < 64) : Nat.Prime n ↔ p16FastPrime n = true := by
  simp only [p16FastPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro hp
    refine ⟨hp.two_le, fun m hm => ?_⟩
    by_contra hc
    have hd : n % m = 0 := by omega
    rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  · rintro ⟨h2, h⟩
    by_contra hp
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hlt := (Nat.not_prime_iff_minFac_lt h2).mp hp
    have hmin2 : 2 ≤ Nat.minFac n := (Nat.minFac_prime (by omega)).two_le
    have hmin8 : Nat.minFac n < 8 := by nlinarith
    have hmod : n % Nat.minFac n = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    have := h (Nat.minFac n) hmin8
    omega

theorem p16Count_eq (n : ℕ) (hn : n ≤ 64) :
    Nat.count Nat.Prime n = Nat.count (fun m => p16FastPrime m = true) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (by omega)]
    by_cases h : Nat.Prime n
    · simp [h, (p16FastPrime_iff n (by omega)).mp h]
    · have h' : ¬ p16FastPrime n = true := fun h' => h ((p16FastPrime_iff n (by omega)).mpr h')
      simp [h, h']

theorem p16Primes_check : (∀ k, k < 15 →
    p16Primes.getD k 0 < p16Primes.getD (k + 1) 0 ∧
      Nat.count (fun j => p16FastPrime (p16Primes.getD k 0 + j) = true)
        (p16Primes.getD (k + 1) 0 - p16Primes.getD k 0) = 1) ∧
    (∀ k, k < 16 → p16FastPrime (p16Primes.getD k 0) = true ∧ p16Primes.getD k 0 < 64) ∧
    Nat.count (fun m => p16FastPrime m = true) (p16Primes.getD 0 0) = 0 := by
  decide +kernel

theorem p16Primes_count (k : ℕ) (hk : k < 16) :
    Nat.count (fun m => p16FastPrime m = true) (p16Primes.getD k 0) = k := by
  induction k with
  | zero => exact p16Primes_check.2.2
  | succ k ih =>
    obtain ⟨hlt, hc⟩ := p16Primes_check.1 k (by omega)
    have e : p16Primes.getD (k + 1) 0 =
        p16Primes.getD k 0 + (p16Primes.getD (k + 1) 0 - p16Primes.getD k 0) := by
      omega
    rw [e, Nat.count_add, ih (by omega), hc]

theorem p16Primes_nth (k : ℕ) (hk : k < 16) : Nat.nth Nat.Prime k = p16Primes.getD k 0 := by
  obtain ⟨hf, hb⟩ := p16Primes_check.2.1 k hk
  have hp : Nat.Prime (p16Primes.getD k 0) := (p16FastPrime_iff _ hb).mpr hf
  have h := Nat.nth_count hp
  rw [p16Count_eq _ hb.le, p16Primes_count k hk] at h
  exact h

theorem p16_prod : (Finset.range 16).prod (Nat.nth Nat.Prime) = 32589158477190044730 := by
  rw [Finset.prod_congr rfl (fun k hk => p16Primes_nth k (Finset.mem_range.mp hk))]
  decide +kernel

def p16PowMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m
    else (if e % 2 = 0 then 1 else b) * p16PowMod m fuel (b * b % m) (e / 2) % m

theorem p16PowMod_eq (m : ℕ) : ∀ fuel b e, e < 2 ^ fuel → p16PowMod m fuel b e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [p16PowMod]
  | succ f ih =>
    intro b e he
    have he2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at he
      omega
    have hsplit : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    simp only [p16PowMod]
    split_ifs with h0 h2
    · subst h0
      simp
    · rw [ih _ _ he2, ← Nat.pow_mod, one_mul, Nat.mod_mod, ← pow_two, ← pow_mul]
      congr 2
      omega
    · rw [ih _ _ he2, ← Nat.pow_mod, Nat.mul_mod_mod, ← pow_two, ← pow_mul, ← pow_succ']
      congr 2
      omega

theorem p16_cast_pow (P b e : ℕ) (he : e < 2 ^ 140) :
    ((b : ZMod P)) ^ e = ((p16PowMod P 140 b e : ℕ) : ZMod P) := by
  rw [p16PowMod_eq P 140 b e he, ZMod.natCast_mod, Nat.cast_pow]

theorem p16_natCast_eq_one (P x : ℕ) : ((x : ℕ) : ZMod P) = 1 ↔ x % P = 1 % P := by
  rw [← Nat.cast_one (R := ZMod P), ZMod.natCast_eq_natCast_iff']

theorem p16_mem_of_dvd (q : ℕ) (hq : q.Prime) :
    ∀ L : List ℕ, (∀ a ∈ L, Nat.Prime a) → q ∣ L.prod → q ∈ L := by
  intro L
  induction L with
  | nil =>
    intro _ h
    rw [List.prod_nil, Nat.dvd_one] at h
    exact absurd h hq.one_lt.ne'
  | cons a L ih =>
    intro hL h
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · have h2 := (Nat.prime_dvd_prime_iff_eq hq (hL a List.mem_cons_self)).mp h1
      rw [h2]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (fun b hb => hL b (List.mem_cons_of_mem _ hb)) h1)

theorem p16_lucas_check :
    (1062053250251407755176413469419400772901 - 1 = p16Primes.prod ^ 2) ∧
    (p16PowMod 1062053250251407755176413469419400772901 140 2
        (1062053250251407755176413469419400772901 - 1) % 1062053250251407755176413469419400772901 =
      1 % 1062053250251407755176413469419400772901) ∧
    (∀ q ∈ p16Primes, p16PowMod 1062053250251407755176413469419400772901 140 2
        ((1062053250251407755176413469419400772901 - 1) / q) %
          1062053250251407755176413469419400772901 ≠
      1 % 1062053250251407755176413469419400772901) := by
  decide +kernel

theorem p16_prime : Nat.Prime 1062053250251407755176413469419400772901 := by
  have hb : 1062053250251407755176413469419400772901 - 1 < 2 ^ 140 := by norm_num
  have hall : ∀ a ∈ p16Primes, Nat.Prime a := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have hk16 : k < 16 := hk
    obtain ⟨hf, hb'⟩ := p16Primes_check.2.1 k hk16
    rw [← List.getD_eq_getElem _ 0 hk]
    exact (p16FastPrime_iff _ hb').mpr hf
  obtain ⟨hsq, hone, hq⟩ := p16_lucas_check
  apply lucas_primality _ ((2 : ℕ) : ZMod 1062053250251407755176413469419400772901)
  · rw [p16_cast_pow _ _ _ hb, p16_natCast_eq_one]
    exact hone
  · intro q hqp hdvd
    rw [hsq] at hdvd
    have hmem := p16_mem_of_dvd q hqp p16Primes hall (hqp.dvd_of_dvd_pow hdvd)
    rw [p16_cast_pow _ _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb), Ne,
      p16_natCast_eq_one]
    exact hq q hmem

theorem wishpool_solution : wishpool_target_prop := by
  have hc : campbell 16 = 1062053250251407755176413469419400772901 := by
    rw [campbell, p16_prod]
    norm_num
  exact ⟨hc, hc ▸ p16_prime⟩
