# Recursive Water and the moving pins

[Moving-pin study](../paper/sweep.md) · [Replay](water_scan.py) · [Ten measurements](water_scan.csv)

## Which water equations entered this test?

[Recursive Water, pp. 55–56 and 87–89](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/80ba94c73712574b846d0ab847dd61b430cce5c2/notebook/031_Emergent_Z_and_Recursive_Water/recursive_water.pdf) describes three orientation angles per domain. The [Lab replay](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/80ba94c73712574b846d0ab847dd61b430cce5c2/notebook/TriOcta_Lab/water.py) uses noisy phase updates on a periodic ring. It saves the sixfold and eightfold deviations $d_m$ along with polarity. We retain the complex phase information as well.

$$
Z_m=\frac13\sum_{j=1}^3 e^{im\theta_j},\qquad d_m=1-\Re Z_m,\qquad m=6,8 .
$$

I ran the Lab's regression test against all three historical scripts using seed 24. Every stored phase in the historical branch matched. Among the 800,000 domain observations, 5,252 low-noise, 3,811 high-noise and 24 biased samples met the existing neutral condition $|\sum_j e^{i\theta_j}|<0.30$. The cross-check below uses these 9,087 selected observations. They are correlated and are not an independent sample of actual water.

The phase model supplies angular patterns for a controlled measurement problem. The incompressible fluid equations evolve a velocity field with pressure and viscosity. No equation of state, conversion from phase to stress or tuning of viscosity follows from the ring. The test below introduces its own explicit mapping.

## A smooth velocity field for a known answer

For each recorded triple and each m, use the horizontal stream function

$$
\psi_m=c_m\Re[Z_m(x-iy)^m]e^{-(x^2+y^2+z^2)},\qquad u_m=(-\partial_y\psi_m,\partial_x\psi_m,0).
$$

Sum the two fields. Mixed derivatives cancel in the divergence. These are smooth finite-energy snapshots with azimuthal readout along $z=r/2$ given by

$$
\frac{(u_m)_\theta}{r}=c_m(m-2r^2)r^{m-2}e^{-5r^2/4}\Re[Z_m e^{-im\phi}].
$$

Choose $c_m$ so the prefactor is 1 at $r=0.6$. For every fixed radius, the true angular mean vanishes. Both modes are even, so the opposing endpoint gives the same tangential readout using its own tangent. We follow one inclined pin and its opposite. The reported error is the absolute value of the measured mean in these normalized units. It is a test of contamination of the angular mean, separate from estimating the viscous term in the moving-pin study.

## Why 30° helps, and why it can be insufficient

At fixed radius the sample mean of a harmonic on n uniform azimuths vanishes unless n divides its order. Six positions make the sixth harmonic appear constant. Eight do that to the eighth. Twelve cancel both. A second six-point set starting 30° later makes a complete twelve-point set.

Now follow the spiral $r_k=0.6 q^{k/n}$, $\phi_k=2\pi k/n$ for $0\le k<n$. Each azimuth samples a different amplitude when $q=0.84$. Equal angular spacing no longer suffices. A second sweep starting at 30° still reverses the sixth harmonic at every matched radius, while the eighth harmonic can remain. Adding 22.5° to both starting positions also flips the eighth.

For an angular mode m the four copies at identical radii and offsets 0°, 30°, 22.5° and 52.5° multiply the complex response by

$$
\frac14(1+e^{-im\pi/6})(1+e^{-im\pi/8}).
$$

This is zero for m = 6 or 8, even if amplitude varies arbitrarily with radius. At m = 48 it equals one. This cancellation needs matched radii and the same underlying field across copies. Performing four consecutive turns with continued shrinkage does not achieve it.

| Length factor q | Sampling protocol | Opposed pairs | Mean absolute error | Largest error |
|---:|---|---:|---:|---:|
| 1 | 6 phases | 6 | 0.517889 | 0.998316 |
| 1 | 8 phases | 8 | 0.294327 | 0.863753 |
| 1 | 12 phases | 12 | < 1e−15 | < 1e−15 |
| 0.84 | 6 phases | 6 | 0.422517 | 0.816121 |
| 0.84 | 12 phases | 12 | 0.011751 | 0.035706 |
| 0.84 | 6 phases, two offsets | 12 | 0.008903 | 0.026214 |
| 0.84 | 6 phases, four offsets | 24 | < 1e−15 | < 1e−15 |

A fixed-radius angular sample has independent value here. Rotation and shrinkage together introduce an ambiguity that either motion alone would avoid. These two angular families do not cover all possible angular variations of a fluid.

## Reproduce

Reference files are in [Research 031](https://github.com/pzychozen/tri-octagon-toy-kernel/tree/80ba94c73712574b846d0ab847dd61b430cce5c2/notebook/031_Emergent_Z_and_Recursive_Water). Run the Lab regression from its TriOcta_Lab folder with the original dependencies and a noninteractive plotting backend.

~~~cmd
conda activate torment
set MPLBACKEND=Agg
python -B tests\water_checks.py --originals
~~~

From the three-pin repository, with the toy-kernel checkout alongside it, the second command also reproduces all ten rows of the table from the historical angle data. The first command needs only NumPy.

~~~cmd
python -B analysis\water_scan.py
python -B analysis\water_scan.py ..\tri-octagon-toy-kernel\notebook\031_Emergent_Z_and_Recursive_Water\neutral_seed24.csv
~~~
