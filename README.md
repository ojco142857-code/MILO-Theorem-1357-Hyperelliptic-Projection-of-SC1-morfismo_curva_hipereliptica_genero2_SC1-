# Teorema #1357 de MILO — Proyección hiperelíptica de SC1

**Guillermo Antonio Rojas Avilés** · MILO · Honda, Tolima, Colombia · 20 de diciembre de 2026  
[Proyecto MILO](https://cuadradosmagicos3x3.com/)

## Español

[Artículo científico](Articulo_Cientifico_Teorema_1357.pdf) · [Demostración completa](Demostracion_Completa_Teorema_1357.pdf)

La sección 8.101 de MILO estudia tres ecuaciones de norma en el nivel triprimo. El original figura en `FORMAL_N3/CurvaGenero5yE2E3_SC1_8_101.lean`, líneas 148–175. Para enteros con $A^2+B^2=R^2$, ponemos $V_1=u^2-v^2$ y $V_2=2uv$. Si $c_p^2=R^2V_1^2+B^2V_2^2$ y $c_q^2=A^2V_1^2+R^2V_2^2$, entonces para $v\ne0$ se obtiene

$$t=(u/v)^2,\qquad y=uvc_pc_q/v^6,\qquad y^2=t f(t)g(t),$$

$$f(t)=R^2(t-1)^2+4B^2t,\qquad g(t)=A^2(t-1)^2+4R^2t.$$

Para $ABR\ne0$ los factores son separables y su resultante es $16(A^4+A^2B^2+B^4)^2$. El modelo liso tiene género dos. En $(3,4,5)$, el punto $(4,962)$ no recupera las dos raíces, pues ambos factores valen 481. El criterio exacto de retorno a las normas para $t>0$ exige que $t$ y $f(t)$ sean cuadrados racionales. Los filtros restantes de SC1 siguen siendo necesarios. El cierre global de N3 y la cuestión general 9/9 para cuatro o más factores primos permanecen abiertos.

## English

[Article in Spanish](Articulo_Cientifico_Teorema_1357.pdf) · [Full proof in Spanish](Demostracion_Completa_Teorema_1357.pdf)

Theorem #1357 maps simultaneous norm solutions to the curve displayed above. The two reciprocal quadratic factors have no common root when $ABR\ne0$. The double cover branches at five finite points and at infinity, so its smooth projective model has genus two. For positive rational $t$, a rational point lifts to the norm equations precisely when both $t$ and $f(t)$ are rational squares. The point $(4,962)$ on the $(3,4,5)$ fiber exhibits the loss of square-class information. The global three-prime case and the general nine-square problem remain open.

## Reproducción / Reproduction

Con Lean 4.36.0 y Mathlib v4.36.0, desde esta carpeta en Bash o WSL, ejecute en serie las siguientes órdenes. La primera instalación requiere acceso a las dependencias.  
With Lean 4.36.0 and Mathlib v4.36.0, run these commands from this directory in Bash or WSL. Initial setup requires access to dependencies.

```sh
export LEAN_NUM_THREADS=1
lake update
lake exe cache get
lake build Teorema1357MorfismoHipereliptica
lake env lean -j 1 Teorema1357MorfismoHipereliptica.lean
lake env lean -j 1 Teorema1357MorfismoHiperelipticaVerificado.lean
```

[Extracto / Original theorem](Teorema1357MorfismoHipereliptica.lean) · [Extensiones / Extensions](Teorema1357MorfismoHiperelipticaVerificado.lean) · [Registro / Log](verificacion_lean_registro.txt) · [Auditoría / Audit](VERIFICACION_FINAL_LEAN.txt)

La verificación registrada utilizó Lean directamente con Mathlib local. Se certificaron siete declaraciones distintas. La prueba geométrica está en el texto.  
The recorded run used Lean directly with local Mathlib. Seven distinct declarations were checked. The genus calculation is a written proof. The two editable LaTeX sources accompany the PDFs.
