// Page configuration.  The constants below are the only places that name the GitHub App and the
// controller.  Query parameters override them (used by the page test):
//   ?controller=URL   base URL of the controller (the page reads URL/status)
//   ?status=URL       the campaign's status.json
//   ?campaign=URL     the campaign's campaign.json

export const DEFAULT_REPO = 'chai314/-K-NOT_THEORY';

// The slug of the GitHub App "PanDMONium": its name in lower case, with dashes for spaces.
// If the name "PanDMONium" was taken and the App is called "PanDMONium Runner", set this to
// 'pandmonium-runner'.  The install link on the page is built from it.
export const APP_SLUG = 'pandmonium';

// The public URL of the controller (the Cloudflare Worker "pandmonium-controller", see
// controller/SETUP.md).  Change it if the Worker has another subdomain.
export const CONTROLLER_URL = 'https://pandmonium-controller.REPLACE-WITH-YOUR-SUBDOMAIN.workers.dev';

const RAW = `https://raw.githubusercontent.com/${DEFAULT_REPO}/vol/ledger/research/exact/volunteer`;
export const DEFAULT_CAMPAIGN_URL = `${RAW}/campaigns/N36-pilot/campaign.json`;
export const DEFAULT_STATUS_URL = `${RAW}/ledger/N36-pilot/status.json`;

/** Read the configuration.  `location` is window.location (or any object with an href). */
export function readConfig(location) {
  const page = new URL(location.href);
  const q = page.searchParams;
  const url = (name, fallback) => (q.get(name) ? new URL(q.get(name), page).href : fallback);
  return {
    repo: DEFAULT_REPO,
    appSlug: APP_SLUG,
    controllerUrl: url('controller', CONTROLLER_URL).replace(/\/+$/, ''),
    statusUrl: url('status', DEFAULT_STATUS_URL),
    campaignUrl: url('campaign', DEFAULT_CAMPAIGN_URL),
  };
}

/** The three links of the "Contribute" steps.  `user` is the volunteer's GitHub name, or ''. */
export function links(cfg, user) {
  const name = cfg.repo.split('/')[1];
  const ok = /^[A-Za-z0-9-]{1,39}$/.test(user || '');
  return {
    fork: `https://github.com/${cfg.repo}/fork`,
    actions: ok ? `https://github.com/${user}/${name}/actions` : null,
    install: `https://github.com/apps/${cfg.appSlug}/installations/new`,
  };
}
