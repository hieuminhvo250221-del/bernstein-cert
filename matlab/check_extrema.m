function check_extrema()
% Independent floating-point cross-check of all labeled claims.
% Run in MATLAB or GNU Octave with addpath('matlab'); check_extrema
    root = fileparts(fileparts(mfilename('fullpath')));
    rows = jsondecode(fileread(fullfile(root, 'cases.json')));
    for i = 1:numel(rows)
        if iscell(rows)
            row = rows{i};
        else
            row = rows(i);
        end
        coeff = flipud(cellfun(@rational, row.power(:)));
        band = cellfun(@rational, row.band(:));
        derivative = polyder(coeff.');
        stationary = roots(derivative);
        real_roots = real(stationary(abs(imag(stationary)) < 1e-10));
        xs = [0; 1; real_roots(real_roots > 0 & real_roots < 1)];
        ys = polyval(coeff.', xs);
        tol = 1e-10 * max([1; abs(coeff)]);
        inside = min(ys) >= band(1)-tol && max(ys) <= band(2)+tol;
        fprintf('%-18s  [%12.7g, %12.7g]  %s\n', row.id, min(ys), max(ys), row.expected);
        if strcmp(row.expected, 'proved')
            assert(inside, row.id);
        elseif strcmp(row.expected, 'refuted')
            assert(~inside, row.id);
        end
        if strcmp(row.id, 'grid_trap')
            assert(min(polyval(coeff.', linspace(0, 1, 65))) > 0);
            assert(abs(min(ys) + 0.25) < tol);
        end
    end
end

function x = rational(token)
    parts = strsplit(token, '/');
    x = str2double(parts{1});
    if numel(parts) == 2
        x = x / str2double(parts{2});
    end
    assert(isfinite(x) && numel(parts) <= 2);
end
