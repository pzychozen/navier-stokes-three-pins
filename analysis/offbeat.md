# Moving one reading off the clock beat

[Replay](offbeat.py) · [288 comparisons](offbeat.csv) · [Original torus experiment](torus_spin.md)

**Keeping 257 readings and exactly the same elapsed time, we distinguished eight turns from 264 by moving reading 128 half an interval later.** The velocity vectors differed by 2.118971869 in Euclidean norm for either helicity of the test flow. The same maneuver left eight turns and 520 indistinguishable.

## Reconstructing the measurement

The observer winds $W$ times in the middle unit of a flight, taking the outer half of the Research 047 torus from upper A to lower A. Following the original timing, set

$$
R=2/\sqrt6,\quad r=(1/\sqrt2+1/2)/3,\quad
\rho=R+r\sin(\pi q),\quad z=r\cos(\pi q),\quad t=1/8+q.
$$

The azimuth is $\theta=\pi/2+2\pi W q$ and the horizontal position is $(x,y)=\rho(\cos\theta,\sin\theta)$. First take $q=j/256$ with zero-based indices $0,\ldots,256$. The eight-turn and 264-turn observers differ by $j$ full turns. Their positions, times and velocity vectors agree at all 257 samples. The code checks direct trigonometric evaluation up to roundoff, then uses integer remainders to demonstrate exact coincidence in the numerical representation.

Now replace $j=128$ by $128.5$. This moves one reading forward by $1/512$ of the middle flight. The 256 other observations remain identical. The position chord at the moved time is 2.437715867. The clock knows its timestamps. This comparison deliberately hides the angular speed and any record of the path between observations.

### Why 2.119 appears

Use the same decaying ABC solution with signed helicity $\sigma=\pm1$ in both candidates,

$$
u=e^{-0.1t}
(\sigma\sin z+1.2\cos y,\;0.8\sigma\sin x+\cos z,\;1.2\sigma\sin y+0.8\cos x).
$$

Half a step introduces half a turn of relative phase. The two positions are $(x,y,z)$ and $(-x,-y,z)$, so

$$
\Delta u=\sigma e^{-0.1t}(0,\;1.6\sin x,\;2.4\sin y).
$$

Its norm is independent of the helicity sign. Trying every possible half-step individually gives a minimum **1.091598** at index 248, median **1.786917**, and maximum **2.149931** at index 114. Only indices 128 and 142 round to 2.119. The sweep includes index zero as a timing diagnostic, which shifts the first reading. The main comparison at 128 preserves both endpoints.

There is a simple lower bound. Since $|x|,|y|\le R+r<\pi/2$, each sine has absolute value at least $2/\pi$ times the absolute input. Hence the norm is at least $(3.2/\pi) R e^{-0.1125}$ everywhere on these paired half-turn positions. For this discrete sweep, an additive vector error with norm strictly less than **0.545799** still leaves the measured velocity closer to the correct one of the two known templates at any of the half-step locations. That threshold is half the sampled minimum, rounded down. It assumes exact timestamps, matching helicity and exact templates.

## Which speeds survive?

The integer-turn candidates still agreeing at all unchanged times are $W'=8+256k$ for integers $k$. At least one of indices 1 and 255 remains unchanged and is coprime to 256. At a replacement slot $q=(j+a/b)/256$, with reduced fraction $a/b$, the relative phase in turns is $kj+ka/b$. Thus

$$
\text{chord}=2\rho|\sin(\pi k a/b)|,\qquad
\text{same position}\ \Longleftrightarrow\ b\mid k.
$$

For this ABC flow at the same time and height, equal velocity also implies equal position. Its second component determines $\sin x$ and thus $x$ in this range. The third component then determines $\sin y$ and thus $y$. This injectivity uses the specific field.

| Fractional shift at 128 | First larger indistinguishable winding | Velocity gap at 264, positive | Velocity gap at 264, negative |
|---|---:|---:|---:|
| 0 | 264 | 0 | 0 |
| 1/2 | 520 | 2.1190 | 2.1190 |
| 1/3 | 776 | 2.2459 | 1.6013 |
| 1/5 | 1,288 | 1.4881 | 0.9711 |
| 1/12 | 3,080 | 0.5131 | 0.4647 |
| 5/12 | 3,080 | 2.1817 | 1.9919 |

**The denominator controls the repeat period. The numerator can improve the separation of a particular pair.** Changing 1/12 to 5/12 greatly improves this pair, although other pairs can get closer. Across different slots the surviving indices $k$ must be divisible by the least common multiple of the denominators. Combining a half and a third leaves period six in $k$. Adding a twelfth changes that period to twelve.

## What the reading cannot certify

Consider the exact unforced periodic shear $u=(0,0,e^{-0.1t}\cos x)$ with viscosity 0.1 and constant pressure. Its divergence and transport term vanish, and diffusion gives the time derivative. Evenness makes the two midpoint velocities identical while their $x$ derivatives have opposite signs at the selected index. Timing off the usual grid cannot guarantee velocity discrimination in an unknown flow. Resolving two proposed trajectories also gives no uniform bound on fluid gradients between readings.

From the repository root run `python -B analysis/offbeat.py` to verify the table and controls. Add `--write` to regenerate the CSV. Each row summarizes all 256 candidate slots for a shift, alias index from 1 to 24, and helicity. No new native dynamics or additional readings enter this test.
