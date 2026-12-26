# Can a returning seed steer the next measurement?

[Interactive map](../examples/return-scan.html) · [Tables](return_scan.csv) · [Replay code](return_scan.py) · [Original launches](seeds.md) · [Torus and flow](torus_spin.md)

**The first return was especially useful when a sensor repeatedly failed in the same part of its flight.** A three-bit report then matched the best geometry score available to a planner who knew every future outage. When the fault moved independently, the improvement over a strong fixed route nearly disappeared. Clean measurements produced identical decisions with and without feedback.

Try launch 26 of seed 24 in the map. Set one returned trip and six lost readings per trip, with shifting faults. Move the first loss from index 5 to 4. The clock changes the second trip from +840° to −840°. In the example with the first two losses at index 5, it chooses 840° again on trip three. The fixed route uses 600° for that trip.

## Physical inputs and proposed additions

We start a separate mission at each of **7,026 recorded emission events**, keeping pairs separate, across preparations 24 to 36. Preparations 34 and 35 emitted nothing. The starting gap is the emitted channel. The side is the sign of the SeedWorld vertical launch component, with zero going upward. For example, tick 196 of preparation 24 starts two missions on distinct lanes. The launches give positions and directions. The observer never receives the preparation number, field, helicity, clock history or future losses.

Each mission uses four proposed [Research 047 transits](../examples/torus-model.js), always open, one tick from the center to a gap, 12 ticks per transit and two ticks via the center before the next. The intervening center turn allows a new spin command with no acceleration charge. We retain the six seams, the two radial bridges and the outer half of the torus. For departure $j$ in thirds of a turn, starting side $b$ and signed step count $s$, the 13 middle readings use $q=k/12$, $k=0,\ldots,12$, and

$$
\rho=R+r\sin(\pi q),\qquad
z=br\cos(\pi q),\qquad
\theta=\pi/2+2\pi(j+sq)/3.
$$

The next departure uses the opposite side and gap $j+s$ modulo three. Allowed schedules start with $+5$ and then consume one 5 and two 7s in any order, with either sign for each. All 24 schedules have the same total rotation magnitude of eight turns, the same sum of squared spin speeds, time, nominal sample count and delivered sample count. On the middle segment the two speed magnitudes are $5/28.8$ and $7/28.8$ turns per tick. Physical actuator costs, sensor storage and return-channel coding are outside this comparison.

There are two different traps.

* **Aliasing within one transit.** Bearings repeat every $36/\gcd(36,|s|)$ sample intervals. Both speed magnitudes give a period of 36, so the 13 bearings in each complete report are distinct.
* **Retracing across transits.** From the arrival gap, a spin of $-s$ traces the previous route backwards. At fraction $1-q$ the angular coordinate in thirds is $j+s-s(1-q)=j+sq$. The height agrees because the side changes too. Every sensor direction can look distinct on an individual pass while the pair misses whole regions. A repeat measurement may still help with drops or temporal change.

The torus path, return report, choice of speed and simulated outages are added rules. The native kernel and SeedWorld drag law are unchanged. This tests whether reports can guide a readout. It supplies no evidence that SeedWorld already communicates with the controller.

## What reaches the clock

Every flight loses a contiguous block of 0, 3 or 6 readings beginning at one of the first eight indices, numbered from zero. These are intentionally simple synthetic failures. In the shifting model each starting index is independent and uniform. In the persistent model the first index repeats. The controller knows the fault family and block size. On return it gets the list of delivered indices. For nonzero losses the **first missing index** completely describes that list, requiring three bits. Field values are for scoring only. An unknown outage process or an unlabelled packet stream would require a different receiver.

For an area-weighted $12$ by $24$ midpoint grid on the outer half of the torus, let $d_i$ be the Euclidean distance from site $i$ to the nearest delivered sample. Normalize the weights $w_i$ proportional to $\rho_i$ to sum to one. The terminal cost is

$$
L=\sum_i w_i d_i^2.
$$

The planner enumerates every schedule and all $8^4=4096$ offset histories. For persistent faults there are only eight distinct histories, repeated equally. In the shifting model each step of backward induction chooses the allowed next spin that minimizes the average remaining cost over the eight possible outcomes. In the persistent model, once the first report arrives, there is only one possible continuation of the outage. The fixed control minimizes the full mean over the same 24 schedules. All plans share a first action. Consequently the persistent controller can select the best remaining plan for its known offset, matching a clairvoyant geometry planner on this finite set. Solutions within $10^{-12}$ are treated as ties. The code checks that every pair of histories with the same first $k$ reports has the same command for flight $k+1$.

The best fixed sequence is $+5,-7,+5,-7$ in all five conditions. With six shifting losses, feedback picks nine different sequences. It changes the third flight to the faster magnitude in 576 of the 4,096 histories. Exact enumeration gives RMS design distances of 0.31090 fixed and 0.30997 adaptive for shifting faults, versus 0.29760 and 0.29212 for persistent ones. The result is an average over the stated fault law. Individual schedules can do worse.

## Did better coverage improve the flow measurement?

The independent scorer uses a $19$ by $38$ midpoint grid oriented to each departure, and both helicities of the [exact decaying ABC flow](torus_spin.md). Each birth resets local time to zero in its own copy of the flow. For zero-based transit $l$ the time at sample $q$ is

$$
t=0.02\left(1+14l+12(0.1+0.8q)\right).
$$

The target is the velocity at birth. Use the nearest delivered sample, preferring the earliest within squared-distance tolerance $10^{-12}$. For each mission compute the area-weighted sum of squared vector errors divided by the corresponding sum for the target. The table takes the square root of the mean ratio. One random offset history per birth is paired across all policies. These are 7,026 missions on the same two analytic fields, with repeated seam geometries. They are not 7,026 independent fluid configurations.

| Six of 13 lost per flight | Shifting + | Shifting − | Persistent + | Persistent − |
|---|---:|---:|---:|---:|
| Backtrack +5, −5, +7, −7 | 21.20% | 21.49% | 20.27% | 20.64% |
| Forward +5, +5, +7, +7 | 18.92% | 18.70% | 18.33% | 18.20% |
| Best fixed geometry | 18.48% | 18.40% | 17.88% | 17.75% |
| Shuffled feedback plans | 18.60% | 18.52% | 18.11% | 18.00% |
| **Causal returns** | **18.45%** | **18.34%** | **17.56%** | **17.42%** |
| Assuming the wrong fault law | 18.59% | 18.48% | 18.01% | 17.86% |

Shuffling randomly permutes the feedback-selected routes among missions while preserving their counts. The independent design score in that row uses the product of marginal probabilities. The oracle row in the CSV can see all future offsets and is excluded from the usable set. Registered scores remove known exponential decay as a check on spatial error. Group 0 contains every launch, 24 isolates the 1,227 original launches, and −1 covers the other 5,799.

For **seed 24 alone**, positive-helicity error under persistent six-reading losses fell from 17.83% to 17.53%. There is also a counterexample. With three persistent losses across all launches the design score improved slightly while the positive-helicity velocity error *rose* from 15.125% to 15.145%. Minimizing distance on one grid does not minimize velocity error on another. With no losses, fixed and feedback both scored 12.96% for positive helicity.

The measurements recover part of a known smooth solution. They give neither a uniform estimate of hidden angular derivatives nor control of the whole fluid. The next discriminating experiment would conceal whether outages persist and charge the controller for extra reports. A learned policy should beat the fixed route on new outage patterns after paying those charges.

## Repeat

From the repository root run `python -B analysis/return_scan.py` to verify the 105 CSV rows and the embedded policy table. Add `--write` to regenerate both. The experiment uses NumPy's default generator with seed 271047. Run `node examples/return-scan-test.mjs` to check the offline decision table, prefix invariance and sample display calculations. The interactive example shows selected offsets, separate from the random assignments in the scored study.
