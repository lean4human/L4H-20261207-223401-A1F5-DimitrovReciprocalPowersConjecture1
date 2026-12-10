import Target

/-!
Proof of Dimitrov's Conjecture 1 for every `n ≥ 2` and `k ≥ 1`.

Write `x = φ(n)^k`, `y = ψ(n)^k`, `z = σ(n)^k`, `P = (n + 1)^k` and `Q = (n - 1)^k`.
Then `(x + y + z)(1/x + 1/y + 1/z) = 3 + (x/y + y/x) + (x/z + z/x) + (y/z + z/y)`,
and the right-hand side equals `5 + 2 (P^2 + Q^2) / (P Q)`.

For `n ≥ 2` we have `φ(n) ≤ n - 1`, `ψ(n) ≥ n + 1` and `σ(n) ≥ n + 1`, so
`0 < x ≤ Q ≤ P ≤ y` and `P ≤ z`. Whenever `0 < x ≤ Q ≤ P ≤ y`,
`x/y + y/x - (P^2 + Q^2)/(P Q) = (yP - xQ)(yQ - xP) / (x y P Q) ≥ 0`.
This bounds the first two pairs, and `y/z + z/y ≥ 2` bounds the third.
-/

/-- For `0 < x ≤ Q ≤ P ≤ y`, the ratio sum of `x` and `y` dominates that of `Q` and `P`. -/
theorem dim_pair (x y P Q : ℝ) (hx : 0 < x) (hQ : 0 < Q) (hxQ : x ≤ Q) (hQP : Q ≤ P)
    (hPy : P ≤ y) : (P ^ 2 + Q ^ 2) / (P * Q) ≤ x / y + y / x := by
  have hP : 0 < P := lt_of_lt_of_le hQ hQP
  have hy : 0 < y := lt_of_lt_of_le hP hPy
  have hxy : x ≤ y := le_trans hxQ (le_trans hQP hPy)
  have h1 : x * Q ≤ y * P := mul_le_mul hxy hQP hQ.le hy.le
  have h2 : x * P ≤ Q * y := mul_le_mul hxQ hPy hP.le hQ.le
  have key : (P ^ 2 + Q ^ 2) * (y * x) ≤ (x * x + y * y) * (P * Q) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hPQ : 0 < P * Q := mul_pos hP hQ
  have hyx : 0 < y * x := mul_pos hy hx
  rw [div_add_div _ _ hy.ne' hx.ne']
  first
    | exact (div_le_div_iff₀ hPQ hyx).mpr key
    | exact (div_le_div_iff hPQ hyx).mpr key
    | (rw [← sub_nonneg, div_sub_div _ _ hyx.ne' hPQ.ne']
       exact div_nonneg (by nlinarith [key]) (mul_pos hyx hPQ).le)

/-- The ratio sum of two positive reals is at least two. -/
theorem dim_two (y z : ℝ) (hy : 0 < y) (hz : 0 < z) : 2 ≤ y / z + z / y := by
  have hzy : 0 < z * y := mul_pos hz hy
  rw [div_add_div _ _ hz.ne' hy.ne']
  first
    | (rw [le_div_iff₀ hzy]; nlinarith [sq_nonneg (y - z)])
    | (rw [le_div_iff hzy]; nlinarith [sq_nonneg (y - z)])

/-- Expansion of the product of a sum and the sum of reciprocals. -/
theorem dim_expand (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (x + y + z) * (1 / x + 1 / y + 1 / z) =
      3 + (x / y + y / x) + (x / z + z / x) + (y / z + z / y) := by
  have e : (x + y + z) * (1 / x + 1 / y + 1 / z) =
      x / x + y / y + z / z + (x / y + y / x) + (x / z + z / x) + (y / z + z / y) := by
    ring
  rw [e, div_self hx, div_self hy, div_self hz]
  ring

/-- The real inequality, for any `a ≤ N - 1` and `b, c ≥ N + 1`. -/
theorem dim_real (a b c N : ℝ) (k : ℕ) (hN : 2 ≤ N) (ha : 0 < a) (haN : a ≤ N - 1)
    (hb : N + 1 ≤ b) (hc : N + 1 ≤ c) :
    (a ^ k + b ^ k + c ^ k) * (1 / a ^ k + 1 / b ^ k + 1 / c ^ k) ≥
      (5 * (N ^ 2 - 1) ^ k + 2 * (N + 1) ^ (2 * k) + 2 * (N - 1) ^ (2 * k)) /
        (N ^ 2 - 1) ^ k := by
  have hQ : 0 < (N - 1) ^ k := pow_pos (by linarith) k
  have hP : 0 < (N + 1) ^ k := pow_pos (by linarith) k
  have hx : 0 < a ^ k := pow_pos ha k
  have hy : 0 < b ^ k := pow_pos (by linarith) k
  have hz : 0 < c ^ k := pow_pos (by linarith) k
  have hxQ : a ^ k ≤ (N - 1) ^ k := pow_le_pow_left₀ ha.le haN k
  have hQP : (N - 1) ^ k ≤ (N + 1) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
  have hPy : (N + 1) ^ k ≤ b ^ k := pow_le_pow_left₀ (by linarith) hb k
  have hPz : (N + 1) ^ k ≤ c ^ k := pow_le_pow_left₀ (by linarith) hc k
  have hD : (N ^ 2 - 1) ^ k = (N + 1) ^ k * (N - 1) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  have hU : (N + 1) ^ (2 * k) = ((N + 1) ^ k) ^ 2 := pow_mul' (N + 1) 2 k
  have hV : (N - 1) ^ (2 * k) = ((N - 1) ^ k) ^ 2 := pow_mul' (N - 1) 2 k
  have hPQ : 0 < (N + 1) ^ k * (N - 1) ^ k := mul_pos hP hQ
  have ht : (((N + 1) ^ k) ^ 2 + ((N - 1) ^ k) ^ 2) / ((N + 1) ^ k * (N - 1) ^ k) *
      ((N + 1) ^ k * (N - 1) ^ k) = ((N + 1) ^ k) ^ 2 + ((N - 1) ^ k) ^ 2 :=
    div_mul_cancel₀ _ hPQ.ne'
  have hR : (5 * (N ^ 2 - 1) ^ k + 2 * (N + 1) ^ (2 * k) + 2 * (N - 1) ^ (2 * k)) /
        (N ^ 2 - 1) ^ k =
      5 + 2 * ((((N + 1) ^ k) ^ 2 + ((N - 1) ^ k) ^ 2) / ((N + 1) ^ k * (N - 1) ^ k)) := by
    rw [hD, hU, hV, div_eq_iff hPQ.ne']
    linear_combination (-2 : ℝ) * ht
  have hL := dim_expand (a ^ k) (b ^ k) (c ^ k) hx.ne' hy.ne' hz.ne'
  have h1 := dim_pair (a ^ k) (b ^ k) ((N + 1) ^ k) ((N - 1) ^ k) hx hQ hxQ hQP hPy
  have h2 := dim_pair (a ^ k) (c ^ k) ((N + 1) ^ k) ((N - 1) ^ k) hx hQ hxQ hQP hPz
  have h3 := dim_two (b ^ k) (c ^ k) hy hz
  linarith

/-- Dedekind's `ψ(n)` exceeds `n` for `n ≥ 2`. -/
theorem dim_psi_gt (n : ℕ) (hn : 2 ≤ n) :
    n < n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1)) := by
  have hn0 : n ≠ 0 := by omega
  have hprod : n.primeFactors.prod (fun p => p ^ (n.factorization p)) = n := by
    first
      | exact Nat.prod_factorization_pow_eq_self hn0
      | (have h := Nat.prod_factorization_pow_eq_self hn0
         rw [Finsupp.prod, Nat.support_factorization] at h
         exact h)
  calc n = n.primeFactors.prod (fun p => p ^ (n.factorization p)) := hprod.symm
    _ < n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1)) := by
      apply Finset.prod_lt_prod_of_nonempty₀
      · intro p hp
        exact pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
      · intro p hp
        have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
        have he : 0 < n.factorization p :=
          hpp.factorization_pos_of_dvd hn0 (Nat.mem_primeFactors.mp hp).2.1
        obtain ⟨e, he'⟩ : ∃ e, n.factorization p = e + 1 := ⟨n.factorization p - 1, by omega⟩
        rw [he', Nat.add_sub_cancel, pow_succ]
        have hpos : 0 < p ^ e := pow_pos hpp.pos e
        nlinarith
      · exact Nat.nonempty_primeFactors.mpr (by omega)

/-- The divisor sum `σ(n)` is at least `n + 1` for `n ≥ 2`. -/
theorem dim_sigma_ge (n : ℕ) (hn : 2 ≤ n) : n + 1 ≤ ArithmeticFunction.sigma 1 n := by
  have hn0 : n ≠ 0 := by omega
  rw [ArithmeticFunction.sigma_one_apply]
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    rw [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h
    · rw [h]
      exact Nat.one_mem_divisors.mpr hn0
    · rw [h]
      exact Nat.mem_divisors_self n hn0
  have h1n : (1 : ℕ) ≠ n := by omega
  calc n + 1 = ∑ d ∈ ({1, n} : Finset ℕ), d := by
        rw [Finset.sum_pair h1n, Nat.add_comm]
    _ ≤ ∑ d ∈ n.divisors, d := Finset.sum_le_sum_of_subset hsub

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn k _hk
  dsimp only
  have ha : (0 : ℝ) < (Nat.totient n : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have haN : (Nat.totient n : ℝ) ≤ (n : ℝ) - 1 := by
    have h : Nat.totient n + 1 ≤ n := Nat.totient_lt n (by omega)
    have h' : ((Nat.totient n : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
    linarith
  have hb : (n : ℝ) + 1 ≤
      ((n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1)) : ℕ) : ℝ) := by
    have h : n + 1 ≤ n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1)) :=
      dim_psi_gt n hn
    exact_mod_cast h
  have hc : (n : ℝ) + 1 ≤ ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) := by
    have h := dim_sigma_ge n hn
    exact_mod_cast h
  have hN : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact dim_real _ _ _ _ k hN ha haN hb hc
